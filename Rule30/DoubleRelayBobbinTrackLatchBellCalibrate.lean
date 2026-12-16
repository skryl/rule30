import Rule30.DoubleRelayBobbinTrackLatchBellMeter

/-! The first two highs of any compiled input have unscaled interval
one modulo seven. They provide the normalization for any common clock
factor 2^e. The normalization needs only one stored residue. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Lead (v : Word) := ∃u,v=false::false::u

theorem lead {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :
    Lead (input a c w) := by
  have g : Z 2 <+: headBlock a false (bank a c) :=
    frame_left _ (Nat.le_trans (by decide) (port_positive a false))
  obtain ⟨u,e⟩ := g
  rw [input,framed,panel,←e,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

variable {P v : Word} {H : Prop} {r : Nat → Nat}

theorem start (P : Word) (g : Lead v) : Adj (initial P v) 0 8 := by
  obtain ⟨u,rfl⟩ := g
  let x := initial P (false::false::u)
  have w : 8<x.tape.length := by
    change 8<(Weave.input _).length
    rw [Weave.length,List.length_cons,List.length_cons];omega
  refine ⟨(Timing.cut x 0 (by omega)).2.trans rfl,(Timing.cut x 8 w).2.trans rfl,?_ ,?_⟩
  · decide
  intro k l y t
  have h := (Timing.cut x k (by omega)).2.symm.trans t
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Bool.false_ne_true (Option.some.inj (show some false=some true from h))

theorem first_gap (t : Tuned P) (h : Emitter P v H) (g : Lead v) (e : Honest P v r)
    (z : First P v 0 (r 0)) (launch : Bool) :
    digit (dates P v launch r) 0=1 := by
  have x := start P g
  have a : r 0=0 := Nat.eq_zero_of_not_pos (fun y => z.2.2 0 (Nat.le_refl _) y x.1)
  have b : r 1=8 := (e 0).unique (by rw [a];exact x)
  rw [digit,dates,dates,show 0+1=1 from rfl,b,a,value t h launch x]
  unfold tone weight
  decide +kernel

def adjust (d : Nat → Nat) (i : Nat) := d 0*d 0*d i%7

theorem adjust_scale (e z : Nat) :
    (2^e%7)*(2^e%7)*(2^e*z%7)%7=z%7 := by
  rw [Nat.mul_assoc (2^e%7),Nat.mod_mul_mod,Nat.mul_left_comm,
    Nat.mod_mul_mod,←Nat.mul_assoc,Nat.mul_mod_mod,←Nat.mul_assoc,
    ←Nat.pow_add,←Nat.pow_add,
    show e+e+e=3*e by omega,Nat.mul_mod,TrackClock.eight,Nat.one_mul,Nat.mod_mod]

theorem adjusted (d f : Nat → Nat) (e : Nat) (a : f 0=1)
    (h : ∀i, f i<7) (b : ∀i,d i=2^e*f i%7) : adjust d=f := by
  funext i
  rw [adjust,b,b,a,Nat.mul_one,adjust_scale,Nat.mod_eq_of_lt (h i)]

theorem automatic (t : Tuned P) (h : Emitter P v H) (g : Lead v) (q : Honest P v r)
    (z : First P v 0 (r 0)) (launch : Bool) (a e : Nat) :
    adjust (digit (fun k => a+2^e*dates P v launch r k))=digit (dates P v launch r) := by
  apply adjusted _ _ e (first_gap t h g q z launch) (fun _ => Nat.mod_lt _ (by decide))
  intro i
  rw [digit,digit,Nat.add_sub_add_left,←Nat.mul_sub,Nat.mul_mod_mod]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
