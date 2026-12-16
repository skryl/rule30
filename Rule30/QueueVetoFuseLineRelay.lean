import Rule30.QueueVetoFuseLineFirst
import Rule30.QueueVetoFuseLinePath

/-! Any number of hops. The same single-cell 010 is absent
at every earlier date at each downstream receiver, including
immediately before the first passage. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false

variable {x : Row} {s : Int} {t n : Nat}

theorem clean (h : live x s) (e : t+5<26*n) :
    run x t (s-13*↑n)=run bare (t+7*n) (place 0) := by
  have v := path h t
  rw [v.1 _ (by unfold front center;omega),background]
  apply same
  have q : phase (19+t)+(s-13*↑n-front s t)=
      638+39*↑((t+7*n)%11:Nat)+143*(1+3*↑((t+7*n)/11:Nat)-2*↑n) := by
    unfold phase front center;omega
  rw [q,Int.add_mul_emod_self_left]

private theorem sample : ∀ i : Fin 6,∀ z : Fin 32,
    (ribbon ((21+i.val)%26)).testBit z.val=true →
      z.val.testBit (i.val/2)=trailer i.val := by decide +kernel

theorem repeatBit (h : live x s) (l : 0<n) (i : Fin 6) :
    run x (26*n-5+i.val) (s-13*↑n)=trailer i.val := by
  let t := 26*n-5+i.val
  let m := front s t
  let y := run x t
  have a := (path h t).2
  rw [show t%26=(21+i.val)%26 by unfold t;omega] at a
  have q := sample i ⟨word y m 5,Center.Reverse.short ..⟩ a
  dsimp only at q
  rw [Center.word_bit _ _ (by omega),show m+↑(i.val/2)=s-13*↑n by
    unfold m front center t;omega] at q
  exact q

theorem relay (h : live x s) (l : 0<n) :
    First x (s-13*↑n) (26*n) := by
  refine endFirst (by omega) ?_ (repeatBit h l)
  rintro t e ⟨u,v,w,z⟩
  apply quiet 0 (t+7*n)
  rw [pulse,show t+7*n-2=t-2+7*n by omega,show t+7*n-1=t-1+7*n by omega,
    ←clean h (by omega),←clean h (by omega),←clean h e]
  exact ⟨by omega,v,w,z⟩

theorem repeatHop (h : live x s) (l : 0<n) :
    First x (s-13*↑n) (26*n) ∧ live (run x (26*n)) (s-13*↑n) :=
  ⟨relay h l,renew h _⟩

end Rule30.QueueVeto.FuseLine
