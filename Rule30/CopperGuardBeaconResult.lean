import Rule30.CopperGuardBeaconMarker

/-!
A fixed pattern in the sequence of physical head cells,
starting with the first loader command. There is no deadline,
rank label, chosen polarity or arming threshold in the pattern.
The reader following the actual Move chain is still required.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (live state)
open GuardSentinel (key)

variable (p : Program) (w : Word)

def marker (i : Nat) := key (table p) (line w) (2*i)+12
def event := seen (table p) (line w)

theorem boundary (i : Nat) :
    marker p w i+12=key (table p) (line w) (2*i+1) := by
  rw [marker,GuardSentinel.keyNext]

theorem atMarker (i : Nat) (g : live p w i) :
    let q := table p
    let v := line w
    let k := marker p w i
    let u := date q v k
    let t := date q v (k+12)
    Visit q v k u ∧ high q v k u ∧
    Visit q v (k+12) t ∧ (high q v (k+12) t ↔ halted (state p w i)) := by
  let q := table p
  let v := line w
  let k := marker p w i
  have l := liveThrough p w i g
  have h := GuardSentinel.reaches q v _ l
  rw [←boundary] at h
  have a : Visit q v k (date q v k) :=
    trace _ _ _ (fun j z => h j (by unfold k at z;omega))
  have b := trace _ _ _ h
  refine ⟨a,?_,b,?_⟩
  · have f : (state q v (2*i)).tape=true::bars (state p w i).tape := by
      rw [even _ _ _ g];rfl
    exact (rawSlot _ _ (i:=2*i) (r:=12) a (by decide) f).mpr ⟨rfl,rfl⟩
  dsimp only
  rw [boundary] at b ⊢
  rw [pulse _ _ b,odd _ _ _ g,haltedData]

theorem complete (h : Halts CTS.next halted (CTS.initial p w)) : event p w := by
  obtain ⟨i,g,e⟩ := GuardSentinel.firstEmpty p w h
  obtain ⟨a,b,c,d⟩ := atMarker p w i g
  exact ⟨_,_,_,a,b,c,d.mpr e⟩

theorem reflects (h : Halts CTS.next halted (CTS.initial (table p) (line w))) :
    Halts CTS.next halted (CTS.initial p w) := by
  apply Classical.byContradiction
  intro z
  obtain ⟨i,g⟩ := h
  have l : live p w i := fun j _ h => z ⟨j,h⟩
  exact liveThrough p w i l i (by omega) g

theorem exactEvent : event p w ↔ Halts CTS.next halted (CTS.initial p w) :=
  ⟨fun h => reflects p w (sound _ _ h),complete p w⟩

theorem atMostOne {k j u v s t : Nat}
    (a : Pair (table p) (line w) k u v) (b : Pair (table p) (line w) j s t) :
    k=j ∧ u=s ∧ v=t := lone _ _ a b

end Rule30.Copper.GuardBeacon
