/**
 * @file Tree-sitter grammar for the QED programming language (.qed)
 * Matches the lexer and parser in src/syntax/ of the QED compiler.
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

const PREC = {
  OR: 1,
  AND: 2,
  BIT_OR: 3,
  BIT_XOR: 4,
  BIT_AND: 5,
  EQUALITY: 6,
  COMPARISON: 7,
  SHIFT: 8,
  TERM: 9,
  FACTOR: 10,
  CAST: 11,
  UNARY: 12,
  POSTFIX: 13,
};

module.exports = grammar({
  name: "qed",

  extras: ($) => [/\s/, $.line_comment, $.block_comment],

  word: ($) => $.identifier,

  conflicts: ($) => [
    [$._type, $.slice_type],
  ],

  rules: {
    source_file: ($) => repeat($._item),

    // =========================================================================
    // Comments
    // =========================================================================

    line_comment: (_) => token(seq("//", /[^\n]*/)),

    block_comment: (_) =>
      token(seq("/*", /[^*]*\*+([^/*][^*]*\*+)*/, "/")),

    // =========================================================================
    // Top-level items
    // =========================================================================

    _item: ($) =>
      choice(
        $.import_declaration,
        $.const_declaration,
        $.enum_declaration,
        $.struct_declaration,
        $.extern_function_declaration,
        $.function_declaration,
        $.test_declaration
      ),

    import_declaration: ($) =>
      seq(
        "import",
        field("source", choice($.string_literal, $.module_path)),
        optional(seq("as", field("alias", $.identifier))),
        ";"
      ),

    module_path: ($) =>
      seq($.identifier, repeat(seq("/", $.identifier))),

    const_declaration: ($) =>
      seq(
        "const",
        field("name", $.identifier),
        optional(seq(":", field("type", $._type))),
        "=",
        field("value", $._expression),
        ";"
      ),

    enum_declaration: ($) =>
      seq(
        "enum",
        field("name", alias($.identifier, $.type_identifier)),
        field("body", $.enum_body)
      ),

    enum_body: ($) => seq("{", repeat($.enum_variant), "}"),

    enum_variant: ($) =>
      seq(
        field("name", $.identifier),
        optional(
          seq("=", field("value", seq(optional("-"), $.int_literal)))
        ),
        optional(choice(",", ";"))
      ),

    struct_declaration: ($) =>
      seq(
        "struct",
        field("name", alias($.identifier, $.type_identifier)),
        field("body", $.struct_body)
      ),

    struct_body: ($) => seq("{", repeat($.struct_field), "}"),

    struct_field: ($) =>
      seq(
        field("name", alias($.identifier, $.field_identifier)),
        ":",
        field("type", $._type),
        optional(choice(";", ","))
      ),

    extern_function_declaration: ($) =>
      seq(
        "extern",
        optional(field("link_name", $.string_literal)),
        "fn",
        field("name", $.identifier),
        field("parameters", $.parameter_list),
        optional(seq("->", field("return_type", $._type))),
        repeat($._contract_clause),
        ";"
      ),

    function_declaration: ($) =>
      seq(
        "fn",
        field("name", $.identifier),
        field("parameters", $.parameter_list),
        optional(seq("->", field("return_type", $._type))),
        repeat($._contract_clause),
        field("body", $.block)
      ),

    parameter_list: ($) =>
      seq(
        "(",
        optional(seq($.parameter, repeat(seq(",", $.parameter)), optional(","))),
        ")"
      ),

    parameter: ($) =>
      seq(
        field("name", $.identifier),
        ":",
        field("type", $._type)
      ),

    test_declaration: ($) =>
      seq(
        "test",
        field("name", $.string_literal),
        field("body", $.block)
      ),

    // =========================================================================
    // Formal Verification Contracts
    // =========================================================================

    _contract_clause: ($) => choice($.requires_clause, $.ensures_clause),

    requires_clause: ($) => seq("requires", field("condition", $._expression)),

    ensures_clause: ($) => seq("ensures", field("condition", $._expression)),

    invariant_clause: ($) =>
      seq("invariant", field("condition", $._expression)),

    // =========================================================================
    // Types
    // =========================================================================

    _type: ($) =>
      choice(
        $.pointer_type,
        $.slice_type,
        $.primitive_type,
        $.qualified_type,
        alias($.identifier, $.type_identifier)
      ),

    pointer_type: ($) => seq("*", field("element", $._type)),

    slice_type: ($) =>
      prec.left(
        seq(
          field(
            "element",
            choice(
              $.primitive_type,
              $.qualified_type,
              alias($.identifier, $.type_identifier),
              $.slice_type
            )
          ),
          "[",
          "]"
        )
      ),

    qualified_type: ($) =>
      prec(
        1,
        seq(
          field("module", $.identifier),
          ".",
          field("name", alias($.identifier, $.type_identifier))
        )
      ),

    primitive_type: (_) =>
      choice(
        "int",
        "i64",
        "u8",
        "byte",
        "float",
        "f64",
        "bool",
        "str",
        "ptr",
        "i32",
        "void"
      ),

    // =========================================================================
    // Statements
    // =========================================================================

    block: ($) => seq("{", repeat($._statement), "}"),

    _statement: ($) =>
      choice(
        $.let_statement,
        $.prove_statement,
        $.if_statement,
        $.match_statement,
        $.while_statement,
        $.for_statement,
        $.return_statement,
        $.break_statement,
        $.continue_statement,
        $.assignment_statement,
        $.expression_statement,
        $.block
      ),

    let_statement: ($) =>
      seq(
        "let",
        field("name", $.identifier),
        optional(seq(":", field("type", $._type))),
        "=",
        field("value", $._expression),
        ";"
      ),

    _assign_op: (_) =>
      choice("=", "+=", "-=", "*=", "/=", "&=", "|=", "^=", "<<=", ">>="),

    assignment_statement: ($) =>
      seq(
        field("left", $._expression),
        field("operator", $._assign_op),
        field("right", $._expression),
        ";"
      ),

    _for_step: ($) =>
      choice(
        alias($.for_assignment, $.assignment_expression),
        $._expression
      ),

    for_assignment: ($) =>
      seq(
        field("left", $._expression),
        field("operator", $._assign_op),
        field("right", $._expression)
      ),

    expression_statement: ($) => seq($._expression, ";"),

    prove_statement: ($) =>
      seq(
        "prove",
        "(",
        field("condition", $._expression),
        optional(seq(",", field("message", $.string_literal))),
        ")",
        ";"
      ),

    if_statement: ($) =>
      seq(
        "if",
        field("condition", $._expression),
        field("consequence", $.block),
        optional(
          seq("else", field("alternative", choice($.if_statement, $.block)))
        )
      ),

    match_statement: ($) =>
      seq(
        "match",
        field("value", $._expression),
        field("body", $.match_body)
      ),

    match_body: ($) => seq("{", repeat($.match_arm), "}"),

    match_arm: ($) =>
      seq(
        field("pattern", choice($.wildcard_pattern, $._expression)),
        "=>",
        field("body", $._statement),
        optional(",")
      ),

    wildcard_pattern: (_) => "_",

    while_statement: ($) =>
      seq(
        "while",
        field("condition", $._expression),
        repeat($.invariant_clause),
        field("body", $.block)
      ),

    for_statement: ($) =>
      choice(
        seq(
          "for",
          "(",
          field(
            "initializer",
            choice(";", $.let_statement, $.assignment_statement, $.expression_statement)
          ),
          optional(field("condition", $._expression)),
          ";",
          optional(field("update", $._for_step)),
          ")",
          repeat($.invariant_clause),
          field("body", $.block)
        ),
        seq(
          "for",
          field(
            "initializer",
            choice(";", $.let_statement, $.assignment_statement, $.expression_statement)
          ),
          optional(field("condition", $._expression)),
          ";",
          optional(field("update", $._for_step)),
          repeat($.invariant_clause),
          field("body", $.block)
        )
      ),

    return_statement: ($) =>
      seq("return", optional(field("value", $._expression)), ";"),

    break_statement: (_) => seq("break", ";"),

    continue_statement: (_) => seq("continue", ";"),

    // =========================================================================
    // Expressions
    // =========================================================================

    _expression: ($) =>
      choice(
        $.binary_expression,
        $.cast_expression,
        $.unary_expression,
        $.call_expression,
        $.index_expression,
        $.field_expression,
        $.new_array_expression,
        $.new_struct_expression,
        $.make_slice_expression,
        $.array_literal,
        $.parenthesized_expression,
        $.int_literal,
        $.float_literal,
        $.char_literal,
        $.string_literal,
        $.boolean_literal,
        $.null_literal,
        $.identifier
      ),

    binary_expression: ($) =>
      choice(
        ...[
          ["||", PREC.OR],
          ["&&", PREC.AND],
          ["|", PREC.BIT_OR],
          ["^", PREC.BIT_XOR],
          ["&", PREC.BIT_AND],
          ["==", PREC.EQUALITY],
          ["!=", PREC.EQUALITY],
          ["<", PREC.COMPARISON],
          ["<=", PREC.COMPARISON],
          [">", PREC.COMPARISON],
          [">=", PREC.COMPARISON],
          ["<<", PREC.SHIFT],
          [">>", PREC.SHIFT],
          ["+", PREC.TERM],
          ["-", PREC.TERM],
          ["*", PREC.FACTOR],
          ["/", PREC.FACTOR],
          ["%", PREC.FACTOR],
        ].map(([operator, precedence]) =>
          prec.left(
            /** @type {number} */ (precedence),
            seq(
              field("left", $._expression),
              field("operator", /** @type {string} */ (operator)),
              field("right", $._expression)
            )
          )
        )
      ),

    cast_expression: ($) =>
      prec.left(
        PREC.CAST,
        seq(
          field("value", $._expression),
          "as",
          field("type", $._type)
        )
      ),

    unary_expression: ($) =>
      prec(
        PREC.UNARY,
        seq(
          field("operator", choice("-", "!", "~")),
          field("operand", $._expression)
        )
      ),

    call_expression: ($) =>
      prec(
        PREC.POSTFIX,
        seq(
          field("function", choice($.identifier, $.field_expression)),
          field("arguments", $.argument_list)
        )
      ),

    argument_list: ($) =>
      seq(
        "(",
        optional(
          seq($._expression, repeat(seq(",", $._expression)), optional(","))
        ),
        ")"
      ),

    index_expression: ($) =>
      prec(
        PREC.POSTFIX,
        seq(
          field("object", $._expression),
          "[",
          field("index", $._expression),
          "]"
        )
      ),

    field_expression: ($) =>
      prec(
        PREC.POSTFIX,
        seq(
          field("object", $._expression),
          ".",
          field("field", alias($.identifier, $.field_identifier))
        )
      ),

    new_array_expression: ($) =>
      seq(
        "new",
        field("type", $._type),
        "[",
        field("length", $._expression),
        "]"
      ),

    new_struct_expression: ($) =>
      seq(
        "new",
        field(
          "type",
          choice($.qualified_type, alias($.identifier, $.type_identifier))
        ),
        field("body", $.struct_initializer)
      ),

    struct_initializer: ($) =>
      seq(
        "{",
        optional(
          seq(
            $.field_initializer,
            repeat(seq(",", $.field_initializer)),
            optional(",")
          )
        ),
        "}"
      ),

    field_initializer: ($) =>
      seq(
        field("name", alias($.identifier, $.field_identifier)),
        ":",
        field("value", $._expression)
      ),

    make_slice_expression: ($) =>
      seq(
        "make",
        field("type", $._type),
        "[",
        field("length", $._expression),
        "]"
      ),

    array_literal: ($) =>
      seq(
        "[",
        optional(
          seq($._expression, repeat(seq(",", $._expression)), optional(","))
        ),
        "]"
      ),

    parenthesized_expression: ($) => seq("(", $._expression, ")"),

    // =========================================================================
    // Literals & Identifiers
    // =========================================================================

    int_literal: (_) =>
      token(
        choice(
          /0[xX][0-9a-fA-F_]+/,
          /0[bB][01_]+/,
          /[0-9][0-9_]*/
        )
      ),

    float_literal: (_) =>
      token(
        choice(
          /[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9][0-9_]*)?/,
          /[0-9][0-9_]*[eE][+-]?[0-9][0-9_]*/
        )
      ),

    char_literal: ($) =>
      seq("'", choice($.escape_sequence, /[^'\\\n]/), "'"),

    string_literal: ($) =>
      seq(
        '"',
        repeat(
          choice(
            $.escape_sequence,
            token.immediate(prec(1, /[^"\\\n]+/))
          )
        ),
        '"'
      ),

    escape_sequence: (_) => token.immediate(/\\[ntr\\'"0]/),

    boolean_literal: (_) => choice("true", "false"),

    null_literal: (_) => "null",

    identifier: (_) => /[a-zA-Z_][a-zA-Z0-9_]*/,
  },
});
