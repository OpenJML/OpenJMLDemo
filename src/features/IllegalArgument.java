package features;

public class IllegalArgument {

    public static void main(String ... args) {
        test();
    }

    //@ signals_only IllegalArgumentException; pure // the check throws on purpose (#1380)
    public static void test() {
        //@ check \elemtype(\type(Object)) == \type(boolean);
    }

}
