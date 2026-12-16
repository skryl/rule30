import Rule30.DrumPitchLogicPanel

/-! The selector begins on a blank east and an ultimately periodic
west. To certify this initial row we can run it without any admissions. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open DrumMirror.Rail (shift)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {p : Plan} {n j : Nat} {x : Row} {r : Bool}

theorem blank (p : Plan) (n : Nat) (i : Int) (h : 5≤i) : seed p n i=false :=
  if_neg (by omega)

theorem Armed.idle (h : Armed p n j x r) : Cord.set x false=x := by
  funext i
  by_cases a : i= -1
  · subst i; exact h.pins.1.symm
  exact Cord.replace _ _ _ a

theorem resting (p : Plan) (n j : Nat) :
    Armed p n j (Tern.frame (seed p n) (span n*j)) false := by
  induction j with
  | zero => rw [Nat.mul_zero,zero]; exact boot p n
  | succ j ih =>
    have b := ih.next false
    rw [ih.idle] at b
    rw [Nat.mul_succ,compose]
    exact b

theorem previous (p : Plan) (n j : Nat) (l : 0<j) :
    Stored p n j (station (seed p n) (span n*j)) false := by
  cases j with
  | zero => omega
  | succ j =>
    have b := resting p n j
    have z := b.store false
    rw [b.idle] at z
    have a : blocks (n+4)=span n := by unfold blocks span; omega
    rw [Nat.mul_succ,← a,transition,a]
    exact z

theorem Stored.left (h : Stored p n j x r) (i : Int) (hi : i<0) :
    x i=Supply.west (script p n) j i :=
  (h (-i).toNat).tape i (by have z := Supply.enough _ (positive p n) j (-i).toNat; omega) hi

theorem periodic (p : Plan) (n d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    eventuallyRepeats (seed p n) := by
  have same (j m : Nat) : Supply.tape (script p n) (j+d) m=Supply.tape (script p n) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+d+1=j+1+d by omega,ih]
      simp only [script,cycle j]
  have room : 10≤span n := by unfold span; omega
  have pos : 0<span n*d := Nat.mul_pos (by omega) hd
  have eq := Nat.mul_add (span n) 1 d
  apply half_period (39*(span n*(1+d))-17) (39*(span n*1)-17) (57*(span n*d))
    (10-57*↑(span n*(1+d):Nat)) (by omega)
  intro i l
  let j := i-10+57*↑(span n*(1+d):Nat)
  have neg : j<0 := by unfold j; omega
  have z := (previous p n (1+d) (by omega)).left j neg
  have v := (previous p n 1 (by decide)).left j neg
  rw [station,shift,Supply.west,same 1] at z
  rw [station,shift,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*(span n*(1+d))-17:Nat)=j-(7+18*↑(span n*(1+d):Nat)) by unfold j; omega,
    show i+↑(57*(span n*d):Nat)+↑(39*(span n*1)-17:Nat)=j-(7+18*↑(span n*1:Nat)) by unfold j; omega]
  exact z.trans v.symm

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
