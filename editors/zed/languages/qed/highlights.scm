; Comments
(line_comment) @comment
(block_comment) @comment

; Variables (base fallback; later rules override)
(identifier) @variable

; SCREAMING_SNAKE_CASE constants
((identifier) @constant
  (#match? @constant "^[A-Z][A-Z0-9_]+$"))

; Parameters & special patterns
(parameter
  name: (identifier) @variable.parameter)

(wildcard_pattern) @variable.special

; Imports
(import_declaration
  source: (module_path
    (identifier) @variable))

(import_declaration
  alias: (identifier) @variable)

; Constants
(const_declaration
  name: (identifier) @constant)

; Types & declarations
(primitive_type) @type.builtin
(type_identifier) @type

(enum_declaration
  name: (type_identifier) @enum)

(enum_variant
  name: (identifier) @variant)

(qualified_type
  module: (identifier) @variable
  name: (type_identifier) @type)

; Struct fields & member accesses
(struct_field
  name: (field_identifier) @property)

(field_initializer
  name: (field_identifier) @property)

(field_expression
  field: (field_identifier) @property)

; Enum variant access (e.g. CharKind.Newline)
((field_expression
  object: (identifier) @type
  field: (field_identifier) @variant)
  (#match? @type "^[A-Z]"))

; Module constant access (e.g. math.PI, fs.SEEK_END)
((field_expression
  field: (field_identifier) @constant)
  (#match? @constant "^[A-Z][A-Z0-9_]+$"))

; Functions & calls
(function_declaration
  name: (identifier) @function)

(extern_function_declaration
  name: (identifier) @function)

(call_expression
  function: (identifier) @function)

(call_expression
  function: (field_expression
    object: (identifier) @variable
    field: (field_identifier) @function))

; Built-in functions
((call_expression
  function: (identifier) @function.builtin)
  (#match? @function.builtin "^(print|println|assert|free)$"))

; Literals
(int_literal) @number
(float_literal) @number
(boolean_literal) @boolean
(null_literal) @constant.builtin
(string_literal) @string
(char_literal) @string.special
(escape_sequence) @string.escape

; Formal verification keywords (contracts & proofs)
[
  "requires"
  "ensures"
  "invariant"
  "prove"
] @attribute

; Language keywords
[
  "fn"
  "extern"
  "struct"
  "enum"
  "const"
  "match"
  "let"
  "if"
  "else"
  "while"
  "for"
  "return"
  "break"
  "continue"
  "import"
  "as"
  "new"
  "make"
  "test"
] @keyword

; Operators
[
  "+"
  "-"
  "*"
  "/"
  "%"
  "&"
  "|"
  "^"
  "~"
  "<<"
  ">>"
  "="
  "+="
  "-="
  "*="
  "/="
  "&="
  "|="
  "^="
  "<<="
  ">>="
  "=="
  "!="
  "<"
  "<="
  ">"
  ">="
  "&&"
  "||"
  "!"
  "->"
  "=>"
] @operator

; Punctuation
[
  "("
  ")"
  "["
  "]"
  "{"
  "}"
] @punctuation.bracket

[
  ","
  ";"
  ":"
  "."
] @punctuation.delimiter

(module_path "/" @punctuation.delimiter)
