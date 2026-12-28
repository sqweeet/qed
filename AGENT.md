# AGENT.md — Руководство для разработки компилятора QED

Этот файл описывает архитектуру, жёсткие правила и технические инварианты проекта **QED** (`.qed`, компилятор `qedc`), чтобы любая нейронка или разработчик сразу понимали, как развивать язык чисто и без поломок.

---

## 1. Идея языка QED
**QED** (*Quod Erat Demonstrandum*) — системный компилируемый язык:
- **Простой C-подобный синтаксис** с обязательными `;`, без `.h`-хедеров, с чистыми `import`-ами.
- **Нативный компилятор под Apple Silicon (ARM64 macOS)** — на выходе реальный Mach-O бинарник (не VM и не интерпретатор).
- **Прямой C FFI (`extern fn`)** и линковка `.c`-файлов / библиотек (`-lm`, `-framework`).
- **Встроенная формальная верификация** (`requires`, `ensures`, `invariant`, `prove`, автопроверка деления на 0) с математическими доказательствами и генерацией реальных контрпримеров.
- **LLM-first UX**: `--json` вывод всех ошибок/контрпримеров/отчётов, осмысленные `hint`, встроенные `test "..."`, и актуальная спецификация через `qedc spec`.

---

## 2. Правила архитектуры (ОБЯЗАТЕЛЬНО)

1. **Строгая модульность по папкам — никакой плоской свалки в `src/`!**
   - Корень `src/` содержит только `main.rs`, `lib.rs` и тематические подпапки.
   - Каждый файл отвечает строго за **одну** зону ответственности (ориентир: 100–350 строк; если файл перерастает ~450 строк — распиливать на подмодули).
2. **Ноль лишних зависимостей:** `Cargo.toml` остаётся на чистом Rust stdlib (новые крейты добавлять только по явному согласованию).
3. **Чистая сборка:** `cargo test` и `cargo build --release` обязаны проходить с **0 warning-ов**.
4. **Синхронизация `qedc spec`:** любое изменение синтаксиса, типов, встроенных функций или флагов CLI должно сразу отражаться в `src/cli/spec.rs`.
5. **Тест на каждую фичу:** любая новая конструкция языка, правило верификации или фикс бага сопровождается интеграционным тестом в `tests/integration.rs` (реальная компиляция в ARM64 бинарник и запуск!).

---

## 3. Карта кодовой базы

```text
src/
├── main.rs                    # Точка входа (вызывает cli::run)
├── lib.rs                     # Публичный фасад: verify_file, compile_to_asm, compile_to_binary
├── cli/
│   ├── mod.rs                 # Команды: new, init, verify, build, run, test, asm, spec
│   ├── args.rs                # Разбор флагов (--strict, --json, -o, -l, -framework, .c, -- args)
│   └── spec.rs                # Краткая полная спецификация языка (`qedc spec`)
├── pkg/
│   ├── mod.rs                 # ProjectManifest (`qed.toml`), find_manifest_from, scaffold_project
│   ├── toml.rs                # Zero-dependency мини-парсер TOML (секции, массивы, inline-таблицы)
│   └── deps.rs                # Резолвинг `path` и `git` зависимостей (`.qed/deps/`, `qed.lock`)
├── diagnostics/
│   ├── mod.rs
│   ├── span.rs                # Позиции в исходнике (Span)
│   └── error.rs               # CompileError (код, спан, сниппет, hint, counterexample, JSON)
├── syntax/
│   ├── mod.rs
│   ├── token.rs               # Token и TokenKind
│   ├── lexer.rs               # Лексер
│   ├── ast.rs                 # Нетипизированный AST и Type
│   ├── loader.rs              # Резолвинг import и загрузка графа модулей
│   └── parser/
│       ├── mod.rs             # Верхний уровень (import, struct, extern fn, fn, test) + хелперы
│       ├── stmt.rs            # Инструкции, блоки, контракты (requires/ensures/invariant/prove)
│       └── expr.rs            # Выражения, приоритеты, постфиксы, new, касты
├── sema/
│   ├── mod.rs                 # check_program: мономорфизация, оркестрация и проверка тел
│   ├── mono.rs                # Мономорфизация дженериков (`Vec<T>`, `fn f<T>`) и lowering `impl` методов
│   ├── collect.rs             # Сбор структур, сигнатур и контрактов модулей
│   ├── ir.rs                  # Типизированный IR (CheckedProgram, TFunction, TStmt, TExpr)
│   ├── types.rs               # Разрешение и валидация типов (*T, struct, i32 FFI)
│   └── checker/
│       ├── mod.rs             # FnChecker, области видимости, совместимость типов
│       ├── stmt.rs            # Проверка инструкций, циклов, assert/prove
│       └── expr.rs            # Проверка выражений, вызовов и struct-инициализаторов
├── prover/
│   ├── mod.rs                 # Точка входа verify_program, VerifyMode (Hybrid / Strict)
│   ├── prepare.rs             # Правки IR до проверки: входные значения для ensures, порядок записи
│   ├── effects.rs             # Что может записать функция: поля, байты строк, указатели с двумя типами
│   ├── checks.rs              # Какие проверки остаются в программе; ставит флаги в IR после проверки
│   ├── walk.rs                # Обход IR по всем видам выражений и инструкций
│   ├── report.rs              # ProofObligation, VerificationReport (текст + JSON)
│   ├── hash.rs                # Быстрые хеш-таблицы для внутренних целых ключей
│   ├── linear.rs              # Точные дроби Rat, LinExpr, LinIneq, Form
│   ├── solver/
│   │   ├── mod.rs             # Solver: импликация и достижимость пути, кеши вердиктов
│   │   ├── symbols.rs         # Неизвестные функции: имя, машинный диапазон, происхождение
│   │   ├── path.rs            # Cond (условие пути) и независимые группы условий
│   │   ├── conj.rs            # Раскрытие в DNF и решение по связным группам строк
│   │   └── eliminate.rs       # Fourier-Motzkin + integer branch-and-bound
│   └── symbolic/
│       ├── mod.rs             # FnVerifier, проверка одной функции
│       ├── state.rs           # SymState и SymVal: что известно в точке программы
│       ├── objects.rs         # Личность объектов, алиасы, чтение, запись и забывание полей
│       ├── values.rs          # Новые неизвестные, параметры, длины строк, приведения типов
│       ├── stmt.rs            # Инструкции, блоки, defer, return
│       ├── loops.rs           # Циклы: инварианты, continue, break
│       ├── induction.rs       # Неотрицательные счётчики без инварианта
│       ├── join.rs            # Слияние состояний после ветвления
│       ├── expr.rs            # Вычисление выражений, выделение памяти
│       ├── arith.rs           # Машинная арифметика и сравнения
│       ├── difference.rs      # Сравнение разностей, которые могут переполниться
│       ├── access.rs          # Границы срезов и сырых указателей
│       ├── call.rs            # Вызовы: requires, эффекты, ensures
│       ├── obligation.rs      # Обязательства: вердикт, запись в отчёт, ошибка
│       └── summary/           # Что вызов делает с объектами из аргументов
│           ├── mod.rs         # Сценарии совпадения аргументов и неподвижная точка
│           ├── extract.rs     # Построение сводки по выходам функции
│           └── apply.rs       # Применение сводки в вызывающей функции
├── memory/
│   ├── mod.rs                 # MemoryConfig (zeroize) и analyze_and_lower() (после prover, до opt)
│   ├── summary.rs             # Межпроцедурный анализ: returns_owned и consumes_param (`own`/free)
│   ├── state.rs               # Решётка состояний владения (Owned/MaybeOwned/Arena/Moved/Freed)
│   └── analyzer.rs            # Проверка UAF/Double-Free/Escape (E0406–E0408), RAII, defer, arena
├── opt/
│   ├── mod.rs                 # OptConfig и optimize_program() (после prover, до protect/backend)
│   ├── fold.rs                # Constant folding, алгебраические тождества, shift-редукция, отсечение мёртвых веток
│   ├── dce.rs                 # Dead code elimination (после return/break/continue, proven-нопы)
│   └── peephole.rs            # Таргетный peephole по ARM64 / x86_64 ассемблеру
├── protect/
│   ├── mod.rs                 # ProtectConfig и apply_protection() (после opt, до backend)
│   ├── prng.rs                # XorShift64* PRNG, shuffle, уникальные state IDs
│   ├── predicates.rs          # Математические непрозрачные предикаты (mod 2^64)
│   ├── constants.rs           # Кодирование целых констант (MBA / XOR / Add)
│   ├── strings.rs             # Rolling-XOR шифрование строковых литералов в рантайме
│   ├── symbols.rs             # Скрытие внутренних имён функций (`Lfn_<hex>`) + затирание стека
│   └── flatten.rs             # Control Flow Flattening (диспетчер, decoy-блоки, перемешивание)
└── backend/
    ├── mod.rs                 # Target (arm64-macos, x86_64-linux, x86_64-windows), emit_asm, линковка
    ├── arm64/
    │   ├── mod.rs             # Пролог/эпилог, функции, секция строк, test runner
    │   ├── asm.rs             # Низкоуровневые ARM64-хелперы (immediates, locals, escaping)
    │   ├── stmt.rs            # Кодогенерация инструкций и циклов
    │   ├── expr.rs            # Кодогенерация выражений, SIMD float, print и C FFI
    │   └── protect.rs         # Кодогенерация CFF-диспетчера, MBA-констант и предикатов
    ├── x86_64/                # Linux ELF бэкенд (System V AMD64 ABI, Intel syntax, PIE/PLT)
        ├── mod.rs             # Пролог/эпилог, функции, .rodata, .note.GNU-stack, test runner
        ├── asm.rs             # Хелперы x86_64 (elf_sym, immediates, locals, traps)
        ├── stmt.rs            # Кодогенерация инструкций и циклов
        ├── expr.rs            # Выражения, SSE2 float (xmm0..xmm7), SysV C FFI, printf
        └── protect.rs         # Кодогенерация CFF-диспетчера, MBA-констант и предикатов
    └── x86_64_win/            # Windows PE64/COFF бэкенд (Microsoft x64 ABI, Intel syntax)
        ├── mod.rs             # Пролог/эпилог, функции, .rdata, test runner
        ├── asm.rs             # Хелперы (coff_sym, immediates, locals, shadow-space call wrap)
        ├── stmt.rs            # Кодогенерация инструкций и циклов
        ├── expr.rs            # Выражения, SSE2 float, позиционные аргументы, variadic printf
        ├── memory.rs          # Arena-хелперы, DropPtr/DropSlice, StrBuild под MS x64 ABI
        └── protect.rs         # Кодогенерация CFF-диспетчера, MBA-констант и предикатов
```

### Куда добавлять новые подсистемы в будущем (Roadmap)
- **Расширение оптимизатора (`src/opt/`):** регистровая аллокация для hot-локалов, инлайнинг мелких функций, хвостовая рекурсия (TCO).
- **Расширение `--safe`:** anti-debug / integrity checks, полиморфная перегенерация ключей.
- **Расширение стандартной библиотеки (`std/`):** `std/vec`, `std/map`, `std/net`, `std/json`.
- **Новые теории прувера (`src/prover/`):** нелинейная арифметика, bitvectors.

---

## 4. Критические технические инварианты (НЕ ЛОМАТЬ!)

### ARM64 macOS (Apple Silicon / Darwin ABI)
1. **Выравнивание стека:** `sp` ВСЕГДА кратен **16 байтам** перед любым доступом к памяти через `sp` и любым `bl`.
2. **Раздельные регистры аргументов (AAPCS64):**
   - `int`, `bool`, `str`, `ptr`, `*T`, `i32` передаются в `x0..x7` (свой счётчик).
   - `float` (`f64`) передаётся в `d0..d7` (отдельный независимый счётчик!).
   - Возврат: `float` в `d0`, всё остальное в `x0`.
3. **Variadic ABI на Darwin (`_printf`):** фиксированный формат `fmt` идёт в `x0`, а **все variadic-аргументы идут НА СТЕКЕ `[sp]`**, а НЕ в `x1`/`d0`!
4. **C FFI (`i32`):** при возврате C-шного `int` (`Type::CInt32`) из `extern fn` обязательно делать `sxtw x0, w0` (иначе отрицательные 32-битные значения испортятся).
5. **Раскладка памяти:** все примитивы, указатели и поля `struct` занимают ровно **8 байт** — это гарантирует прямую бинарную совместимость с C-структурами из 64-битных полей (`double`, `int64_t`, указатели).
6. **Параллельная сборка:** временные `.s` и бинарники обязаны включать `pid` + `AtomicUsize` счётчик, иначе параллельные потоки `cargo test` перезапишут файлы друг друга.

### Windows x64 (`x86_64-windows`, PE64/COFF, Microsoft x64 ABI)
1. **Позиционные регистры аргументов:** слот `i` (считая ВСЕ аргументы, включая float!) использует `rcx/rdx/r8/r9` для int/ptr или `xmm0..xmm3` для f64. Если 0-й int и 1-й float — это `rcx` и `xmm1`, а НЕ `xmm0`! Аргументы 4+ идут на стеке ВЫШЕ shadow space: `[rsp + 32]`, `[rsp + 40]`, ... в момент `call` (в кадре callee это `[rbp + 48]` для первого стекового параметра).
2. **Shadow space:** перед КАЖДЫМ `call` выделяются 32 байта (`sub rsp, 32` / `add rsp, 32` вокруг вызова) и `rsp` выровнен по 16 байтам. Все временные значения на стеке лежат ВЫШЕ свежего shadow space — иначе callee их затрёт.
3. **Variadic-вызовы (`printf`, `snprintf`):** f64-аргументы в слотах 0..3 дублируются из `xmmN` в соответствующий целочисленный регистр (`movq rcx/rdx/r8/r9, xmmN`).
4. **Callee-saved:** `rbx, rbp, rsi, rdi, r12..r15` и `xmm6..xmm15` — `xmm6+` НИКОГДА не используются регистровым аллокатором (иначе пришлось бы сохранять/восстанавливать); scratch — только volatile `rax, rcx, rdx, r8..r11` и `xmm0..xmm5`.
5. **COFF-синтаксис:** `.intel_syntax noprefix`, секции `.text` / `.section .rdata,"dr"` / `.data`, без `@PLT`, без `.type`, без `.note.GNU-stack`; символы без ведущего `_`; скрытые функции — `.Lfn_*` (стрипаются как локальные метки).
6. **Расширение `.exe`:** временные и выходные бинарники на Windows обязаны заканчиваться на `.exe` (`src/cli/mod.rs`, `tests/integration.rs`); stdout Windows CRT в text mode переводит `\n` в `\r\n` — сравнения вывода в тестах нормализуются.

### Математический верификатор (Soundness)
1. **Никаких ложных `PROVEN`:** `Proven` возвращается только когда отрицание цели в DNF даёт `Unsat` на каждой конъюнкции. Если вариантов больше `MAX_CLAUSES`, солвер отбрасывает часть посылок: тогда `Unsat` ещё годится, а модель уже нет.
2. **Никаких ложных контрпримеров (`DISPROVEN`):**
   - Если в посылках были отброшены `Opaque`/нелинейные условия, при найденной модели солвер обязан вернуть `Unknown`, а не `Disproven`.
   - Найденная целочисленная модель всегда перепроверяется подстановкой во все исходные целочисленные неравенства.
3. **Режимы проверки:**
   - `Hybrid` (по умолчанию): `Disproven` на контрактах (`requires`/`ensures`/`invariant`/`prove`) = ошибка компиляции; `Unknown` = безопасная рантайм-проверка.
   - `Strict` (`--strict`): любое недоказанное обязательство = ошибка компиляции.
4. **Проверка снимается последней:** прувер не меняет IR по ходу дела. Инструкция может проверяться много раз (шаг цикла на каждом `continue`, `defer` на каждом выходе), и рантайм-проверка исчезает, только если её доказал каждый проход. Непосещённый код сохраняет все проверки.
5. **Факт о поле живёт, пока его никто не мог записать:** каждая запись забывает поле у всех объектов, которые могут совпадать с целью (`may_alias`). Новая конструкция, которая пишет в память или копирует адрес в неотслеживаемое место, обязана попасть в `effects.rs` и вызвать `expose`.
6. **Порядок вычислений един для прувера и всех бэкендов:**
   - Запись `base[index] = value`: база, индекс, значение, затем проверка границ и сама запись. Если индекс или значение могут заменить указатель или срез на пути к месту записи, `prepare::order_stores` выносит вызовы, индекс и значение во временные переменные, и база читается последней.
   - Аргументы вызова вычисляются слева направо, а структуры по значению копируются после всех аргументов.
   - `return value`: значение, затем `defer`, затем `ensures`.
7. **Чужой код:** `extern fn` может записать всё, до чего дотягиваются её указатели. Функция без указателей в параметрах считается не трогающей память программы, если ни одна `extern fn` не принимает функций обратного вызова.

### Коды ошибок (`src/diagnostics/error.rs`)
- `E01xx` — лексер
- `E02xx` — парсер, загрузчик модулей и пакетный менеджер (`import`, `E0253` selective symbol, `E026x` `qed.toml`/deps)
- `E03xx` — тайпчекер и семантика (`E0319` non-exhaustive match, `E0320` const eval)
- `E04xx` — формальный верификатор и анализ памяти (`E0400` prove, `E0401` ensures, `E0402` requires, `E0403` invariant, `E0404` division by zero, `E0405` array bounds / `len >= 0`, `E0406` use-after-free/move/escaping borrow, `E0407` double-free/arena-free, `E0408` arena escape, `E0409` null pointer dereference)
- `E05xx` — ассемблер и линковка (`clang`)

---

## 5. Чеклист проверки после любых правок

```bash
# В корне репозитория qed

# 1. Тесты и чистая release-сборка (0 warning-ов!)
cargo test && cargo build --release

# 2. Строгая формальная верификация + встроенные тесты
./target/release/qedc verify examples/verified/main.qed --strict
./target/release/qedc test examples/verified/main.qed --strict

# 3. C FFI + нативная нейросеть на ARM64
./target/release/qedc run examples/c_ffi/main.qed examples/c_ffi/native.c -lm --strict
./target/release/qedc run examples/neural_net/xor_net.qed -lm
```

*и коммить плиз каждую фичу адекватно там чтобы воркало и типо fix(): .... ну ты понял
