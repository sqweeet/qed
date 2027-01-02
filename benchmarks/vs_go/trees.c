#include <stdio.h>
#include <stdlib.h>
typedef struct Tree { struct Tree *left, *right; } Tree;
static Tree *build(int depth) {
    Tree *t = malloc(sizeof *t);
    if (!t) exit(1);
    t->left = depth ? build(depth - 1) : 0;
    t->right = depth ? build(depth - 1) : 0;
    return t;
}
static long count(const Tree *t) { return t->left ? 1 + count(t->left) + count(t->right) : 1; }
static void drop(Tree *t) { if (t) { drop(t->left); drop(t->right); free(t); } }
int main(void) {
    int deepest = 18;
    Tree *t = build(deepest + 1);
    printf("stretch %ld\n", count(t));
    drop(t);
    Tree *kept = build(deepest);
    for (int depth = 4; depth <= deepest; depth += 2) {
        long rounds = 1L << (deepest - depth + 4), nodes = 0;
        for (long i = 0; i < rounds; i++) { t = build(depth); nodes += count(t); drop(t); }
        printf("%ld %d %ld\n", rounds, depth, nodes);
    }
    printf("kept %ld\n", count(kept));
    drop(kept);
}
