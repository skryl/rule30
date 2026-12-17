import Rule30.PentaTollEastStrikeGridFifoCadenceEven

/-! Two sparse patches suffice to test the first two armed slots
of all Latch.Fixed boards after the padding analysis. The reduction
is a kernel proof. Large Rule 30 evaluations are separate. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Alphabet Z)
open Track.Latch (enlarge bank)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1300

def spike (n : Nat) := true::Z n
def crest := spike 8388607++spike 3145727

theorem spikeLength (n : Nat) : (spike n).length=n+1 := by
  rw [spike,List.length_cons,Track.Z_length]

theorem spikeAt (n i : Nat) (h : i<n+1) :
    (spike n)[i]?=some (decide (i=0)) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [spike,List.getElem?_cons_succ,Z,List.getElem?_replicate,if_pos (by omega)]
    rfl

theorem crestLength : crest.length=11534336 := by
  rw [crest,List.length_append,spikeLength,spikeLength]

theorem crestAt (i : Nat) (h : i<11534336) :
    crest[i]?=some (decide (i=0 ∨ i=8388608)) := by
  rw [crest]
  by_cases b : i<8388608
  · rw [List.getElem?_append_left (by rw [spikeLength];exact b),spikeAt _ _ b]
    simp only [show i≠8388608 by omega,or_false]
  rw [List.getElem?_append_right (by rw [spikeLength];omega),spikeLength,
    spikeAt _ _ (by omega)]
  have y : (i-(8388607+1)=0)=(i=0 ∨ i=8388608) := propext (by omega)
  simp only [y]

theorem beginBank {α : Type} (a : Alphabet α) (c : Track.Controller α) (s : (enlarge a).B=2097152) :
    crest <+: bank a c := by
  have l : crest.length≤(bank a c).length := by rw [crestLength];exact longEnough a c s
  refine List.isPrefix_iff_getElem.mpr ⟨l,fun i p => ?_⟩
  have h : i<11534336 := by rwa [←crestLength]
  have y := (crestAt i h).trans (pair a c s h).symm
  rw [List.getElem?_eq_getElem p,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le p l)] at y
  exact Option.some.inj y

def lead (d : Nat) : Word := [true,false]++Z d++[true]++Z 672987++[true]++Z 8388607++[true]
def banner (d : Nat) := lead d++Z 3145727
def control (d : Nat) := (install gate 0 7).row (lead d)
def allowed (d : Nat) := d=2 ∨ d=6 ∨ d=10

theorem size (d : Nat) : (banner d).length=12207326+d := by
  simp only [banner,lead,List.length_append,List.length_cons,List.length_nil,Track.Z_length]
  omega

theorem fixedHead {α : Type} (a : Alphabet α) (c : Track.Controller α) (s : (enlarge a).B=2097152)
    (z : Track.Latch.port a false=672987) (v : List α) :
    Z 672987++crest <+: Track.Latch.input a c v := by
  have h : Z 672987++crest <+: Track.Latch.headBlock a false (bank a c) := by
    rw [Track.Latch.headBlock,Track.frame,z]
    exact ((List.prefix_append_right_inj _).mpr (beginBank a c s)).trans
      (List.prefix_append _ _)
  exact (h.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

theorem extend (P w u v r : Word) (e : u++((true::v)++(true::r)) <+: w) :
    [true,false]++Z (TrackUniform.pad w)++[true]++u++[true]++v++[true]++r <+: payload P w := by
  rw [literal]
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  rw [TrackUniform.pack]
  simp only [List.append_assoc]
  apply (List.prefix_append_right_inj _).mpr
  apply (List.prefix_append_right_inj (Z (TrackUniform.pad w))).mpr
  have h := (List.prefix_append_right_inj ([true] : Word)).mpr e
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h ⊢
  exact h

theorem mountedBanner (P w : Word) (e : Z 672987++crest <+: w) :
    banner (TrackUniform.pad w) <+: payload P w :=
  extend P w (Z 672987) (Z 8388607) (Z 3145727) e

theorem emptyZ (n j : Nat) : (Z n)[j]?.getD false=false := by
  rw [Z,List.getElem?_replicate]
  split <;> rfl

theorem same (P w : Word) (d : Nat) (e : banner d <+: payload P w)
    (i : Int) (u : i<12207334) :
    image P w i=control d i := by
  rw [image,control,built fixed,built fixed,Controller.row,Controller.row]
  split
  · rfl
  split
  · rfl
  have l : (i-8).toNat<(banner d).length := by rw [size];omega
  obtain ⟨v,r⟩ := e
  rw [←r,List.getElem?_append_left l,banner]
  by_cases b : (i-8).toNat<(lead d).length
  · rw [List.getElem?_append_left b]
  have h : (lead d)[(i-8).toNat]?=none := List.getElem?_eq_none (by omega)
  rw [List.getElem?_append_right (by omega),h]
  exact emptyZ _ _

theorem pickupAt (P w : Word) (d : Nat) (e : banner d <+: payload P w)
    (k : Nat) (l : k≤23) :
    pickup (board P w).x k=pickup (control d) k := by
  unfold pickup
  dsimp only [board]
  apply light_cone
  intro j _ b
  exact same P w d e j (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
