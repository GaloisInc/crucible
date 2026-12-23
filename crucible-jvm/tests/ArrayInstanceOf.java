public class ArrayInstanceOf {
    public static void main(String[] args) {
        Object ints = new int[2];
        System.out.println(ints instanceof int[]);       // true
        System.out.println(ints instanceof long[]);      // false
        System.out.println(ints instanceof Object);      // true

        Object strings = new String[2];
        System.out.println(strings instanceof String[]); // true
        System.out.println(strings instanceof Object[]); // true
        System.out.println(strings instanceof int[]);    // false

        Object grid = new int[2][3];
        System.out.println(grid instanceof int[][]);     // true
        System.out.println(grid instanceof Object[]);    // true
        System.out.println(grid instanceof int[]);       // false

        int[] cast = (int[]) ints;                       // no exception
        System.out.println(cast.length);                 // 2
    }
}
