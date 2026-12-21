# QED for Zed

Syntax highlighting, bracket matching, auto-indentation, and symbol outline for the **QED** programming language (`.qed`) in [Zed](https://zed.dev).

## Local Installation (Dev Extension)

1. Open Zed.
2. Open the Command Palette (`Cmd+Shift+P`) and run **`zed: install dev extension`**.
3. Update `repository` in `extension.toml` to your local path to `editors/tree-sitter-qed` (initialized as a git repo if needed), then select:
   ```text
   <path-to-qed>/editors/zed
   ```
4. Open any `.qed` file — syntax highlighting, brackets, indentation, and outline will activate automatically.

## Updating the Grammar

If you modify `../tree-sitter-qed/grammar.js`:

1. Regenerate the ABI 14 parser:
   ```bash
   cd ../tree-sitter-qed
   tree-sitter generate --abi=14
   tree-sitter test
   ```
2. Commit the changes in `../tree-sitter-qed`:
   ```bash
   git add -A && git commit -m "Update QED grammar"
   git rev-parse HEAD
   ```
3. Update `rev` in `extension.toml` to the new commit SHA.
4. In Zed, run **`zed: install dev extension`** again (or click **Rebuild** in Extensions).
