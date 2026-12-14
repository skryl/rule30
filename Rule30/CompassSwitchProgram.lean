import Rule30.CompassFourSignedEncoding

/-!
A two-part physical update on four adjacent data cells. The
50-tick pass computes a decision H from the current low counter
digit C. Then a 14-tick pass uses this stored H to change the
direction B. The original 21-cell program returns in full.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler
open Plan.Packed (join join_left join_right update update_bit)
open Four (sweep)

def Strip (x : Row) (j : Int) (v : Nat) := ∀ i : Nat, x (j+i)=v.testBit i

variable {x : Row} {j : Int} {v : Nat}

theorem Strip.tick (h : Strip x j v) : Strip (frame x 1) j (update 1 v) := by
  intro i
  rw [Rotor.tick,show j+↑i+1=j+↑(i+1:Nat) by omega,
    show j+↑i+2=j+↑(i+2:Nat) by omega,h,h,h]
  simpa [Plan.Packed.bit,localRule] using (update_bit (L:=1) (i:=i) (j:=0) v).symm

theorem Strip.after (h : Strip x j v) (t : Nat) :
    Strip (frame x t) j (sweep 1 v t) := by
  induction t generalizing x v with
  | zero => rw [origin,sweep];exact h
  | succ t ih => rw [sweep,Nat.add_comm,add];exact ih h.tick

structure Port where
  c : Bool
  h : Bool
  b : Bool
  d : Bool
  deriving DecidableEq, Repr

def raw (x : Row) : Port := ⟨x 7,x 6,x 5,x 4⟩

def Port.code (u : Port) := 8*u.c.toNat+4*u.h.toNat+2*u.b.toNat+u.d.toNat
def Port.low (u : Port) := u.c.toNat+2*u.d.toNat

def Port.prepare (u : Port) : Port :=
  {u with h := u.h ^^ u.c, d := u.d ^^ (!u.c)}

def Port.apply (u : Port) : Port :=
  ⟨!u.c,u.h,u.b ^^ u.h,u.d ^^ u.b⟩

def Port.advance (u : Port) : Port :=
  ⟨!u.c,u.h ^^ u.c,u.b ^^ (u.h ^^ u.c),u.d ^^ (u.b==u.c)⟩

theorem Port.composition (u : Port) : u.prepare.apply=u.advance := by
  obtain ⟨c,h,b,d⟩ := u
  exact (show ∀ c h b d : Bool, let u : Port := ⟨c,h,b,d⟩
    u.prepare.apply=u.advance by decide +kernel) c h b d

theorem Port.arithmetic (u : Port) :
    u.advance.low=(u.low+if u.b then 1 else 3)%4 := by
  obtain ⟨c,h,b,d⟩ := u
  cases c <;> cases b <;> cases d <;> simp [advance,low]

private theorem Port.bits (u : Port) :
    u.code.testBit 0=u.d ∧ u.code.testBit 1=u.b ∧ u.code.testBit 2=u.h ∧
      u.code.testBit 3=u.c := by
  obtain ⟨c,h,b,d⟩ := u
  exact (show ∀ c h b d : Bool, let u : Port := ⟨c,h,b,d⟩
      u.code.testBit 0=d ∧ u.code.testBit 1=b ∧ u.code.testBit 2=h ∧
        u.code.testBit 3=c by decide +kernel) c h b d

def word (v : Nat) (u : Port) := join 1 4 u.code v

theorem load (g : Strip x 8 v) : Strip x 4 (word v (raw x)) := by
  intro i
  rw [word]
  by_cases h : i<4
  · have e := join_left (L:=1) (j:=0) (x:=(raw x).code) (y:=v) (by decide) h
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at e
    rw [e]
    have q := (raw x).bits
    match i with
    | 0 => exact q.1.symm
    | 1 => exact q.2.1.symm
    | 2 => exact q.2.2.1.symm
    | 3 => exact q.2.2.2.symm
    | k+4 => omega
  have e := join_right (L:=1) (j:=0) (n:=4) (i:=i) (x:=(raw x).code) (y:=v) (by omega)
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at e
  rw [e,show (4:Int)+i=8+↑(i-4:Nat) by omega,g]

theorem stored {u : Port} (h : Strip x 4 (word v u)) :
    Strip x 8 v ∧ raw x=u := by
  constructor
  · intro i
    have e := join_right (L:=1) (j:=0) (n:=4) (i:=i+4) (x:=u.code) (y:=v) (by omega)
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel] at e
    rw [show (8:Int)+i=4+↑(i+4:Nat) by omega,h,word,e]
  have f (i : Nat) (hi : i<4) : x (4+i)=u.code.testBit i := by
    rw [h,word]
    simpa [Plan.Packed.bit] using (join_left (L:=1) (j:=0) (x:=u.code) (y:=v) (by decide) hi)
  have a : x 7=u.c := (f 3 (by decide)).trans u.bits.2.2.2
  have b : x 6=u.h := (f 2 (by decide)).trans u.bits.2.2.1
  have c : x 5=u.b := (f 1 (by decide)).trans u.bits.2.1
  have d : x 4=u.d := (f 0 (by decide)).trans u.bits.1
  rw [raw,a,b,c,d]

def program := 0x1cdd69
def middle := 0x1e6207
abbrev Armed (x : Row) := Strip x 8 program
abbrev Decided (x : Row) := Strip x 8 middle

set_option maxRecDepth 3000 in
private theorem checked (u : Port) :
    sweep 1 (word program u) 50=word middle u.prepare ∧
    sweep 1 (word middle u) 14=word program u.apply := by
  obtain ⟨c,h,b,d⟩ := u
  have e : ∀ c h b d : Bool, let u : Port := ⟨c,h,b,d⟩
    sweep 1 (word program u) 50=word middle u.prepare ∧
    sweep 1 (word middle u) 14=word program u.apply := by decide +kernel
  exact e c h b d

theorem decision (a : Armed x) :
    Decided (frame x 50) ∧ raw (frame x 50)=(raw x).prepare := by
  have q := (load a).after 50
  rw [(checked _).1] at q
  exact stored q

theorem command (a : Decided x) :
    Armed (frame x 14) ∧ raw (frame x 14)=(raw x).apply := by
  have q := (load a).after 14
  rw [(checked _).2] at q
  exact stored q

theorem pass (a : Armed x) :
    Armed (frame x 64) ∧ raw (frame x 64)=(raw x).advance := by
  obtain ⟨g,h⟩ := decision a
  rw [show 64=50+14 by decide,add,← Port.composition,← h]
  exact command g

theorem repeated (a : Armed x) (n : Nat) : Armed (frame x (64*n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];exact a
  | succ n ih => rw [Nat.mul_succ,add];exact (pass ih).1

/-- These are three samples of one physical run. In particular the
old direction B is still present when H has finished changing. -/
theorem feedback (a : Armed x) (n : Nat) :
    let t := 64*n
    let u := raw (frame x t)
    let q := raw (frame x (t+50))
    let v := raw (frame x (t+64))
    q=u.prepare ∧ v=q.apply ∧ v.b=(u.b ^^ q.h) ∧
      v.low=(u.low+if u.b then 1 else 3)%4 := by
  let t := 64*n
  have e := repeated a n
  obtain ⟨g,h⟩ := decision e
  dsimp only
  rw [add,add,h,(pass e).2,Port.composition,Port.arithmetic]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Switch
