(const_declaration
  "const" @context
  name: (identifier) @name) @item

(enum_declaration
  "enum" @context
  name: (type_identifier) @name) @item

(struct_declaration
  "struct" @context
  name: (type_identifier) @name) @item

(extern_function_declaration
  "extern" @context
  "fn" @context
  name: (identifier) @name) @item

(function_declaration
  "fn" @context
  name: (identifier) @name) @item

(test_declaration
  "test" @context
  name: (string_literal) @name) @item
