import Rule30.CopperFuseStart
import Rule30.CopperGuardMeetRank

/-! The two installed pins reappear at 31 and 29 on a common return.
A deeper return strip also supplies room for a downstream receiver. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
variable (q : Setup) (a b : Bool)

theorem rayed : Rightmost (frame (start q a b) (128*2^rank q.k)) (start q a b) (pin q) :=
  GuardMeet.transfer (Flag.rayed q true) (upright q a b)

set_option exponentiation.threshold 2048 in
theorem returns {x : Row} (e : ∀i>pin q,x i=Flag.start q true i)
    (i : Int) (l : -1268≤i) (m : 2^600∣q.w) :
    run x (span q) i=x (i-↑(span q)) := by
  obtain ⟨r,h⟩ := m
  have g : Returns x (pin q+1) (128*2^rank q.k) :=
    fun j z => (GuardMeet.transfer (Flag.rayed q true) e).2 _ (by omega)
  have y := (g.deep 1300).repeatAt r 0 (i-↑(span q)) (by unfold Flag.pin;omega)
  have u : 128*2^rank q.k*2^1300*r=span q := by
    rw [Flag.span,h,show 1300=700+600 by decide,Nat.pow_add]
    simp only [Nat.mul_assoc]
  rw [Nat.add_zero,Ruler.origin,u,frame,Int.sub_add_cancel] at y
  exact y

theorem prepared (i : Int) (l : -1268≤i) (m : 2^600∣q.w) :
    standby q (i-↑(span q))=plate q.k true true i := by
  rw [←returns q (above q) i l m,restored]

theorem idle (m : 2^600∣q.w) : start q true true=standby q := by
  have r := contacts q.k true true
  have g := prepared q 31 (by decide) m
  have h := prepared q 29 (by decide) m
  rw [←show pin q=31-↑(span q) from rfl] at g
  rw [show (29:Int)-↑(span q)=pin q-2 by unfold Flag.pin;omega] at h
  funext i
  rw [start]
  split
  · subst i;exact (g.trans r.1).symm
  split
  · subst i;exact (h.trans r.2).symm
  rfl

theorem atRank (i : Int) (h : -1268≤i) (m : 2^600∣q.w) :
    run (start q a b) (span q) i=plate q.k a b i := by
  have r := contacts q.k a b
  rw [returns q (upright q a b) i h m,start,Flag.pin]
  by_cases u : i=31
  · subst i;rw [if_pos rfl];exact r.1.symm
  by_cases v : i=29
  · subst i;rw [if_neg (by omega),if_pos (by omega)];exact r.2.symm
  rw [if_neg (by omega),if_neg (by omega),prepared _ _ h m,unchanged q.k a b _ v u]

theorem received (m : 2^600∣q.w) :
    run (start q a b) (span q) 31=a ∧ run (start q a b) (span q) 29=(!b) := by
  rw [atRank _ _ _ _ (by decide) m,atRank _ _ _ _ (by decide) m]
  exact contacts ..

end Rule30.Copper.Fuse
