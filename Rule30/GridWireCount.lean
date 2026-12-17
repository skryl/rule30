import Rule30.GridWireRestoration

/-!
A counter with three data cells. The leading high identifies the
instant each station receives it. In the four ticks to the next
station the two low data bits decrement and the carry acts on the
third. These writes happen during transport.
-/
namespace Rule30.Grid.Wire.Count

structure Bits where
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq, Repr

def down (a : Bits) : Bits := ⟨!a.b,a.c ^^ !a.b,a.d ^^ (a.b && a.c)⟩
def value (a : Bits) := (1+a.b.toNat+2*a.c.toNat)%4+4*a.d.toNat
def turns (a : Bits) : Nat → Bits
  | 0 => a
  | n+1 => down (turns a n)

theorem decrements (a : Bits) :
    value a<8 ∧ value (down a)=(value a+7)%8 := by
  have d : ∀ b c d,
      let z : Bits := ⟨b,c,d⟩
      value z<8 ∧ value (down z)=(value z+7)%8 := by decide
  exact d a.b a.c a.d

theorem count (a : Bits) (n : Nat) : value (turns a n)=(value a+7*n)%8 := by
  induction n with
  | zero => simpa [turns] using (Nat.mod_eq_of_lt (decrements a).1).symm
  | succ n ih =>
    rw [turns,(decrements _).2,ih,Nat.mul_succ,←Nat.add_assoc,Nat.mod_add_mod]

structure Cells where
  lead : Bool
  one : Bool
  b : Bool
  two : Bool
  c : Bool
  d : Bool
deriving DecidableEq, Repr

def read (x : Row) (i : Int) : Cells := ⟨x i,x (i-1),x (i-2),x (i-3),x (i-4),x (i-5)⟩
def code (a : Bits) : Cells := ⟨true,true,a.b,true,a.c,a.d⟩
def data (y : Cells) : Bits := ⟨y.b,y.c,y.d⟩

def push (z : Cells) (e : Bool) : Cells :=
  ⟨!z.lead, z.one ^^ (z.lead || e), z.b ^^ (z.one || z.lead),
    z.two ^^ (z.b || z.one), z.c ^^ (z.two || z.b), z.d ^^ (z.c || z.two)⟩

theorem shift {x : Row} {i : Int} (e : x (i+1) || x (i+2)) :
    read (step x) (i+1)=push (read x i) (x (i+1)) := by
  change (x (i+1) || x (i+2))=true at e
  simp only [read,push,step,localRule,Int.add_sub_cancel,Int.sub_add_cancel,
    show i+1+1=i+2 by omega,show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
    show i+1-4=i-3 by omega,show i+1-5=i-4 by omega,
    show i-1-1=i-2 by omega,show i-2-1=i-3 by omega,show i-3-1=i-4 by omega,
    show i-4-1=i-5 by omega,show i-2+1=i-1 by omega,show i-3+1=i-2 by omega,
    show i-4+1=i-3 by omega,e,Bool.xor_true]

theorem four (a : Bits) :
    push (push (push (push (code a) true) false) true) false=code (down a) := by
  have e : ∀ b c d,
      let z : Bits := ⟨b,c,d⟩
      push (push (push (push (code z) true) false) true) false=code (down z) := by decide
  exact e a.b a.c a.d

structure Ready (x : Row) (j n : Nat) (a : Bits) : Prop where
  gap : ∀ i,site (j+2*n)<i → i≤site j+1 → x i=pad i
  packet : read x (site (j+2*n))=code a

theorem waiting {x : Row} {j n : Nat} {a : Bits} (h : Ready x j n a)
    (t : Nat) (i : Int) (l : site (j+2*n)+↑t<i) (u : i≤site j+1) :
    run x t i=pad i := still h.gap (by unfold site;omega) _ _ l u

theorem tick {x : Row} {j n : Nat} {a : Bits} (h : Ready x j n a)
    (t : Nat) (l : t<4*n) :
    read (run x (t+1)) (site (j+2*n)+↑(t+1))=push (read (run x t) (site (j+2*n)+↑t)) (decide (t%2=0)) := by
  let r := site (j+2*n)
  have d : run x t (r+↑t+1)=decide (t%2=0) := by
    rw [waiting h _ _ (by unfold r;omega) (by unfold r site;omega),pad,
      show (r+↑t+1)%2=↑(t%2) by unfold r site;omega]
    simp;omega
  have u : (run x t (r+↑t+1) || run x t (r+↑t+2))=true := by
    rw [d,waiting h _ _ (by unfold r;omega) (by unfold r site;omega)]
    simp only [Bool.or_eq_true,pad,decide_eq_true_eq]
    unfold r site
    omega
  have v := shift u
  rw [d] at v
  rw [run,Int.natCast_succ,←Int.add_assoc]
  exact v

theorem next {x : Row} {j n : Nat} {a : Bits} (h : Ready x j (n+1) a) :
    Ready (run x 4) j n (down a) := by
  constructor
  · intro i l u
    exact waiting h _ i (by unfold site at *;omega) u
  have q := tick h 3 (by omega)
  rw [tick h 2 (by omega),tick h 1 (by omega),tick h 0 (by omega),
    Int.natCast_zero,Int.add_zero,run,h.packet,
    show site (j+2*(n+1))+↑(3+1:Nat)=site (j+2*n) by unfold site;omega] at q
  exact q.trans (four _)

theorem advance {x : Row} {j n : Nat} {a : Bits} (h : Ready x j n a)
    (k : Nat) (l : k≤n) : Ready (run x (4*k)) j (n-k) (turns a k) := by
  induction k with
  | zero => simpa [turns,run] using h
  | succ k ih =>
    have prev := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at prev
    rw [Nat.mul_succ,run_add,turns]
    exact next prev

theorem receive {x : Row} {j n : Nat} {a : Bits} (h : Ready x j n a) :
    first x (site j) (4*n) ∧ read (run x (4*n)) (site j)=code (turns a n) ∧
      value (data (read (run x (4*n)) (site j)))=(value a+7*n)%8 := by
  have q := (advance h n (by omega)).packet
  rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at q
  refine ⟨⟨congrArg Cells.lead q,?_⟩,q,?_⟩
  · intro t l
    rw [waiting h _ _ (by unfold site;omega) (by omega),low]
  rw [q]
  exact count a n

end Rule30.Grid.Wire.Count
