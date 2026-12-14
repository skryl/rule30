import Rule30.Tapped

/-!
A one-cell diagnostic at the output of a borrow reaches six other
physical writes. In two other comparisons a single-site change to
either register switches the other register's branch.
-/
namespace Rule30.Ruler.Tapped.Six
open Packet Plan.Packed

structure Strip (x : Row) (a : Nat) : Prop where
  body : Has x (-20) 40 a
  tail : ∀ j ≥ 20, x j=background j

variable {x : Row} {a : Nat}

def beat (a : Nat) := evolve (join 1 40 a CountRail.guard) 12 &&& ones 40
def scan (a : Nat) : Nat → Nat
  | 0 => a
  | t+1 => scan (beat a) t

private theorem guard : Has background 20 40 CountRail.guard := by
  have tile (k : Int) : Has background (20*k) 20 (Weighted.code Weighted.pad) := by
    intro i hi
    rw [background,show ((20*k+↑i)%20).toNat = i by omega]
  exact (tile 1).append (tile 2)

theorem Strip.step (h : Strip x a) : Strip (frame x 12) (beat a) := by
  have r : Has x (-20+↑(40:Nat)) 40 CountRail.guard := by
    intro i hi
    rw [guard i hi,h.tail _ (by omega)];rfl
  have q := (h.body.append r).after (m:=40) 12 (by decide)
  constructor
  · intro i hi
    rw [beat,Nat.testBit_and,show (ones 40).testBit i=true by simp [hi],
      Bool.and_true,q i hi,frame]
    congr 1;omega
  intro j hj
  rw [same h.tail 12 j hj]
  exact congrFun (steady 1) j

theorem Strip.after (h : Strip x a) (n : Nat) :
    Strip (frame x (12*n)) (scan a n) := by
  induction n generalizing x a with
  | zero => simpa [scan,origin]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,add,scan]
    exact ih h.step

theorem Strip.later (h : Strip x a) {n b : Nat} (e : scan a n=b) :
    Strip (frame x (12*n)) b := e ▸ h.after n

theorem Strip.flip (h : Strip x a) (i : Nat) (lt : i<40) :
    Strip (Channel.flipAt x (-20+i)) (a ^^^ 2^i) := by
  constructor
  · intro k hk
    rw [Nat.testBit_xor,Nat.testBit_two_pow,Channel.flipAt,← h.body k hk]
    by_cases eq : k=i
    · simp [eq]
    simp [eq,Ne.symm eq,show (↑k:Int) ≠ ↑i by omega]
  intro j hj
  simp [Channel.flipAt,show j≠ -20+i by omega,h.tail j hj]

def registers (x : Row) := (num (x (-1)) (!x (-4)),num (x (-2)) (x (-6)))
def packed (a : Nat) := (num (a.testBit 19) (!a.testBit 16),num (a.testBit 18) (a.testBit 14))

theorem Strip.read (h : Strip x a) : registers x = packed a := by
  rw [packed,h.body 19 (by decide),h.body 16 (by decide),h.body 18 (by decide),
      h.body 14 (by decide)]
  rfl

def epoch (k : Nat) := ruler.spacing 20*k+36
def begin (k : Nat) := frame seed (epoch k)

private theorem tab : ∀ i : Fin 40, (0xf8710fc710:Nat).testBit i.val = seed (-20+i.val) := by decide +kernel
theorem start (k : Nat) : Strip (begin k) 0xfbf1150d74 := by
  have s : Strip seed 0xf8710fc710 := by
    constructor
    · exact fun i hi => tab ⟨i,hi⟩
    exact fun j hj => patch.2 j (by omega)
  have z : Strip (frame seed 36) 0xfbf1150d74 := s.later (n:=3) (by decide +kernel)
  have eq (j : Int) (hj : -20≤j) : begin k j = frame seed 36 j := by
    have b := ruler.distance 20
    exact ruler.intact 20 k 36 j (by unfold site;omega)
  constructor
  · intro i hi;rw [z.body i hi,eq _ (by omega)]
  intro j hj
  exact (eq _ (by omega)).trans (z.tail j hj)

theorem both (k : Nat) :
    let x := begin k
    let h := Channel.flipAt x (-4)
    let y := frame x 384
    let l := Channel.flipAt y (-2)
    registers x=(0,1) ∧ registers h=(2,1) ∧
    registers y=(1,0) ∧ registers (frame h 384)=(3,2) ∧
    registers l=(1,1) ∧
    registers (frame y 384)=(0,2) ∧ registers (frame l 384)=(0,1) ∧
    registers (frame y 768)=(3,1) ∧ registers (frame l 768)=(1,0) := by
  let x := begin k
  have a := start k
  have b : Strip (Channel.flipAt x (-4)) 0xfbf1140d74 := a.flip 16 (by decide)
  have c : Strip (frame x 384) 0xfbf11b37e5 := a.later (n:=32) (by decide +kernel)
  have d : Strip (Channel.flipAt (frame x 384) (-2)) 0xfbf11f37e5 := c.flip 18 (by decide)
  have p : Strip (frame (Channel.flipAt x (-4)) 384) 0xfbf11ad42d :=
    b.later (n:=32) (by decide +kernel)
  have q := c.later (b:=0xfbf111fe35) (n:=32) (by decide +kernel)
  have r := c.later (b:=0xfbf11e8b88) (n:=64) (by decide +kernel)
  have s := d.later (b:=0xfbf115af8c) (n:=32) (by decide +kernel)
  have t := d.later (b:=0xfbf11b93da) (n:=64) (by decide +kernel)
  dsimp only
  rw [a.read,b.read,c.read,p.read,d.read,q.read,r.read,s.read,t.read]
  decide +kernel

def Changed (x y : Row) (t : Nat) (j : Int) :=
  frame x t j=frame y t j ∧ frame x (t+3072) j ≠ frame y (t+3072) j

private theorem effect {x y : Row} {t a b c d : Nat}
    (p : Strip (frame x t) a) (q : Strip (frame y t) b)
    (r : Strip (frame x (t+3072)) c) (s : Strip (frame y (t+3072)) d)
    (i : Nat) (lt : i < 40)
    (bits : a.testBit i = b.testBit i ∧ c.testBit i ≠ d.testBit i) :
    Changed x y t (-20+i) := by
  rwa [p.body i lt,q.body i lt,r.body i lt,s.body i lt] at bits

theorem six (k : Nat) :
    let a := frame (begin k) 3840
    let x := frame (begin k) 4224
    let y := Channel.flipAt x (-6)
    registers a=(0,0) ∧ registers x=(3,3) ∧ registers y=(3,1) ∧
    Changed x y 0 (-8) ∧ Changed x y 0 (-12) ∧ Changed x y 0 (-15) ∧
    Changed x y 3072 (-18) ∧ Changed x y 3072 (-19) ∧ Changed x y 6144 (-10) := by
  let x := frame (begin k) 4224
  let y := Channel.flipAt x (-6)
  have init := start k
  have a : Strip (frame (begin k) 3840) 0xfbf111a38f :=
    init.later (n:=320) (by decide +kernel)
  have b : Strip x 0xfbf11eca4c := init.later (n:=352) (by decide +kernel)
  have c : Strip y 0xfbf11e8a4c := b.flip 14 (by decide)
  have b0 : Strip (frame x 0) 0xfbf11eca4c := by rw [origin];exact b
  have c0 : Strip (frame y 0) 0xfbf11e8a4c := by rw [origin];exact c
  have b1 : Strip (frame x 3072) 0xfbf11e9807 := b.later (n:=256) (by decide +kernel)
  have c1 : Strip (frame y 3072) 0xfbf11ecb2f := c.later (n:=256) (by decide +kernel)
  have b2 : Strip (frame x 6144) 0xfbf11edbc9 := by
    rw [show 6144=3072+3072 by rfl,add]
    exact b1.later (n:=256) (by decide +kernel)
  have c2 : Strip (frame y 6144) 0xfbf11e9956 := by
    rw [show 6144=3072+3072 by rfl,add]
    exact c1.later (n:=256) (by decide +kernel)
  have b3 : Strip (frame x 9216) 0xfbf11e8cd2 := by
    rw [show 9216=6144+3072 by rfl,add]
    exact b2.later (n:=256) (by decide +kernel)
  have c3 : Strip (frame y 9216) 0xfbf11eda25 := by
    rw [show 9216=6144+3072 by rfl,add]
    exact c2.later (n:=256) (by decide +kernel)
  dsimp only
  rw [a.read,b.read,c.read]
  exact ⟨by decide,by decide,by decide,
    effect b0 c0 b1 c1 12 (by decide) (by decide),
    effect b0 c0 b1 c1 8 (by decide) (by decide),
    effect b0 c0 b1 c1 5 (by decide) (by decide),
    effect b1 c1 b2 c2 2 (by decide) (by decide),
    effect b1 c1 b2 c2 1 (by decide) (by decide),
    effect b2 c2 b3 c3 10 (by decide) (by decide)⟩

end Rule30.Ruler.Tapped.Six
