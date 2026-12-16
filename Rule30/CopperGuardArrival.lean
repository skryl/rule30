import Rule30.CopperGuardRoute
import Rule30.CopperGuardObserve

/-!
Relate a forward report to the complete physical state at the
first flag, including its full tape and launch address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open Plan (Target)
open Queue (Panel panel launch)
open Queue.Echo (Trace Launch)
open Seal (state)
open Siren (after plain First)

variable {p : Target} {L : Trace} {s r i j n T : Nat} {w : Word}

theorem arrival (h : Launch (target p).prog L s j (encode w)) (g : Near s r j)
    (q : Reports p.prog.size (width p) L s r (Bell.phase p i).val T)
    (f : First p (state p i w) n) :
    Launch (target p).prog L T (j+12*(n+1))
      (after (packet p i (plain w)) (4*n+4)).tape := by
  induction n generalizing s r i j w with
  | zero =>
    cases q with
    | @hit _ _ _ b _ u d _ =>
      obtain ⟨v,rfl,_,l⟩ := head h g d
      change Launch _ _ _ (j+12) (after (packet p i (some b::plain v)) 4).tape
      rw [cycle,Siren.write,packet,join]
      exact l
    | @more _ _ _ b t u _ d a _ =>
      obtain ⟨v,rfl,_,_⟩ := head h g d
      exact False.elim (a ((alarm h i v b).mpr f.1))
  | succ n ih =>
    have e : ¬p.marked (state p i w) := f.2 0 (by omega)
    cases q with
    | @hit _ _ _ b _ u d a =>
      obtain ⟨v,rfl,_,_⟩ := head h g d
      exact False.elim (e ((alarm h i v b).mp a))
    | @more _ _ _ b t u _ d a q =>
      obtain ⟨v,rfl,l,m⟩ := head h g d
      have f' : First p (state p (i+1) (v++Bell.emit p i b)) n := by
        rw [←Seal.consume]
        exact ⟨f.1,fun k a => f.2 (k+1) (by omega)⟩
      rw [Siren.safe e] at m
      change Launch _ _ _ _ (encode v++encode (Bell.emit p i b)) at m
      rw [←coupled] at m
      rw [Bell.rotation] at q
      rw [show j+12*(n+1+1)=j+12+12*(n+1) by omega,
        show 4*(n+1)+4=4+(4*n+4) by omega,Siren.add _ 4,regular _ _ _ _ e]
      exact ih m l q f'

theorem ageLe (q : Panel) {a b : Nat} (e : q.stream a=q.stream b) (h : a≤b) :
    a=b := by
  by_cases d : a=b
  · exact d
  have f : 2^b ∣ b-a := by
    apply (q.period a (b-a) b).mp
    rw [Nat.add_sub_of_le h,e,q.band]
    exact fun _ _ _ => rfl
  have := Nat.le_of_dvd (by omega : 0<b-a) f
  have z : b<2^b := Nat.lt_two_pow_self
  omega

theorem uniqueAge (q : Panel) {a b : Nat} (e : q.stream a=q.stream b) : a=b :=
  (Nat.le_total a b).elim (ageLe q e) (fun h => (ageLe q e.symm h).symm)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
