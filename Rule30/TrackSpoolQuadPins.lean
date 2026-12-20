import Rule30.TrackSpoolQuadOrbit

/-! Raw physical products for the eight combinations of state
and data, the two return bits, and the earlier literal records. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def rank (a : Q) := a.lo.toNat+2*a.hi.toNat
def shift (a : Q) (c : Bool) := (3+c.toNat-rank a)%4
def bank (a : Q) (c : Bool) (i : Nat) := 8*i+(2*rank a+c.toNat)
def point (z : Int) (a : Q) (c : Bool) (i : Nat) :=
  pairAt (unitAt z (bank a c i)) (shift a c)
def product (y : Row) (s : Nat) (z : Int) (a : Q) (c : Bool) (i : Nat) (v : Bool) :=
  y (point z a c i-↑(if v then if c then 35 else 29 else 18 : Nat)+↑s)
def ray (z : Int) (r : Nat) := unitAt z r-21
def wire (y : Row) (s : Nat) (z : Int) (r : Nat) (c : Bool) (i : Nat) (v : Bool) :=
  let a := unitAt z i
  let j := if c then a-38 else a
  y ((if v then if c then j-21 else ray z r else j)+↑(s+4:Nat))
def footer (y : Row) (s : Nat) (z : Int) (r n : Nat) (u : Bool) :=
  y (along z r n-↑(if u then 12 else 40 : Nat)+↑s)

variable {x : Row} {z : Int} {s r m i : Nat} {w P : Word} {p b c : Bool} {q a : Q}

theorem rotateTo (q a : Q) (b c : Bool) :
    decide (turn q (shift a c)=(if c then ⟨false,false⟩ else ⟨true,true⟩) ∧ b=c)=
      decide (q=a ∧ b=c) := by
  rcases q with ⟨j,k⟩
  rcases a with ⟨e,f⟩
  cases j <;> cases k <;> cases e <;> cases f <;> cases b <;> cases c <;> decide

theorem level (g : Live x s z q (layer P p r m b)) (l : i<r) :
    Live x s (unitAt z i) q (tile b) :=
  panel (w:=tail P p m b) g l

theorem chosen (g : Live x s z q (layer P p r m b)) (l : bank a c i<r) :
    Live x s (point z a c i) (turn q (shift a c)) (token b) := by
  have h := blocks (n:=4) (b:=b) (level g l) (i:=shift a c) (Nat.mod_lt _ (by decide))
  exact head (v:=token (!b)) h

theorem lights (g : Live x s z q (layer P p r m b)) (l : bank a c i<r) (v : Bool) :
    product (run x s) s z a c i v=(v && decide (q=a ∧ b=c)) := by
  have h := chosen g l
  obtain ⟨_,f,d,e⟩ := switch (turn q (shift a c)) b
  rw [product,←rotateTo q a b c]
  cases v
  · exact Option.some.inj ((peek h (i:=18) (by rw [tokenWidth];decide)).symm.trans e)
  cases c
  · exact Option.some.inj ((peek h (i:=29) (by rw [tokenWidth];decide)).symm.trans d)
  exact Option.some.inj ((peek h (i:=35) (by rw [tokenWidth];decide)).symm.trans f)

theorem top (g : Live x s z q (token b)) :
    Cross.raw x (s+4) z=false ∧ Cross.raw x (s+4) (z-21)=(!b) := by
  have e : (Cross.cross ((code q).take 2) (token b)).2[0]?=some false := by
    rcases q with ⟨j,k⟩
    cases j <;> cases k <;> cases b <;> decide +kernel
  have h := near g (i:=0) (by rw [tokenWidth];decide)
  rw [Int.natCast_zero,Int.sub_zero] at h
  exact ⟨Option.some.inj (h.symm.trans e),
    Option.some.inj ((near g (i:=21) (by rw [tokenWidth];decide)).symm.trans (edge q b).1)⟩

theorem active (g : Live x s z q (layer P p r m b)) :
    Live x s (unitAt z r) q (token b) :=
  head (v:=patch P p m b) (pad (w:=tail P p m b) g)

theorem early (g : Live x s z q (layer P p r m b)) (l : i<r) (c v : Bool) :
    wire (run x (s+4)) s z r c i v=(v && decide (b=c)) := by
  have h := blocks (n:=4) (b:=b) (level g l) (i:=0) (by decide)
  rw [pairAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,turn] at h
  have e := top (head (v:=token (!b)) h)
  have f := top (jump (v:=token (!b)) h (switch q b).1)
  rw [tokenWidth] at f
  have d := (top (active g)).2
  cases v
  · cases c
    · exact e.1
    exact f.1
  cases c
  · cases b <;> exact d
  cases b <;> exact f.2

theorem endAt (g : Live x s z q (ribbon P p r m w)) :
    Live x s (along z r w.length) (sweep P p q (w.take m)) terminal := by
  induction w generalizing m q z with
  | nil =>
    rw [List.length_nil,along,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,List.take_nil,sweep]
    exact g
  | cons b w ih =>
    rw [List.length_cons,down]
    cases m
    · exact ih (pass g)
    rw [List.take_succ_cons,sweep]
    exact ih (pass g)

theorem returnBit (g : Live x s z q (ribbon P p r m w)) (u : Bool) :
    footer (run x s) s z r w.length u=cursor (sweep P p q (w.take m)) u := by
  have h := endAt g
  obtain ⟨a,c⟩ := done (sweep P p q (w.take m))
  cases u
  · exact Option.some.inj ((peek h (i:=40) (by decide +kernel)).symm.trans a)
  exact Option.some.inj ((peek h (i:=12) (by decide +kernel)).symm.trans c)

end Rule30.TrackSpool.Quad
