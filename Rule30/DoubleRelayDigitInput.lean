import Rule30.DoubleRelayDigitRead
import Rule30.DoubleRelayChoiceIndex

/-!
An explicit finite encoder. The two label cells share a packet with
six other bits. The first marker adjoins the packet. Two more markers
separate elapsed time from the magnitude and the padding.
-/
namespace Rule30.Two.RelayDigit
open Feedback
open Feedback.Five (Device)
open Recurrent

def compact (n : Nat) := 8*((7*n+47)/48)

def pad (v : Device) :=
  let d := compact v.turns
  if Guard.check (v.strip d) v.turns d then d else v.delay

theorem clear (v : Device) : v.Clear (pad v) := by
  rw [pad]
  split
  · refine ⟨Guard.checked ?_ (by assumption),?_⟩ <;> unfold compact <;> omega
  exact v.guarded

def work (w : Nat) := Job.load 0 w
def size (p : Table) (w : Nat) := extent (work w) (pad (train p (work w)))
def tag (m w : Nat) := 54*m+72+w
def marked (x : Row) (m w : Nat) : Row := fun i =>
  if i=8 ∨ i=12*m+24 ∨ i=48*m+72+w then true else x i

def raw (p : Table) (w : Nat) (q : Label) :=
  let v := train p (work w)
  marked (v.seed (pad v) (index q)) (size p w) w

def install (p : Table) (w : Nat) (q : Label) :=
  board (work w) (pad (train p (work w))) (raw p w q)

variable {p : Table} {w m : Nat} {q : Label} {i : Int}

theorem prepared (p : Table) (w : Nat) (q : Label) :
    Ready p (work w) q (pad (train p (work w))) (raw p w q) := by
  have a := initialized (clear (train p (work w))) q
  refine ⟨⟨?_,?_⟩,a.clear⟩
  · intro i hi
    simp only [raw,marked,if_neg (show ¬(i=8 ∨ i=12*↑(size p w)+24 ∨ i=48*↑(size p w)+72+w) by omega)]
    exact a.live.base i hi
  intro i hi
  dsimp only [raw,marked]
  rw [if_neg (by omega)]
  exact a.live.data i hi

theorem sites (p : Table) (w : Nat) (q : Label) (i : Int) (h : 6*↑(size p w)+8≤i) :
    install p w q i=decide (i=6*↑(size p w)+8 ∨ i=18*↑(size p w)+24 ∨ i=tag (size p w) w) := by
  change raw p w q (i-6*↑(size p w))=_
  dsimp only [raw,marked]
  split
  · exact (decide_eq_true (by unfold tag;omega)).symm
  rw [Device.seed,if_neg (by omega),if_neg (by omega)]
  exact (decide_eq_false (by unfold tag;omega)).symm

theorem west (p : Table) (w : Nat) (q : Label) (i : Int) (h : i< -66*↑(size p w)) :
    install p w q i=Wall.stripe i := by
  change raw p w q (i-6*↑(size p w))=_
  dsimp only [raw,marked]
  rw [if_neg (by omega),Device.seed,if_pos (by omega)]
  have a := (train p (work w)).exterior (pad (train p (work w)))
  rw [span] at a
  change Pad.Fixed _ (size p w) at a
  rw [a _ (by omega),Wall.stripe,Wall.stripe]
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

def magnitude (v : List Bool) := v.tail.tail.length
def initial (v : List Bool) : Label := (v.headD false,v.tail.headD false)
def input (w : Nat) (q : Label) := q.1::q.2::List.replicate w true
def encoding (p : Table) := patch Parity.period
  (fun v => -66*↑(size p (magnitude v)))
  (fun v => 120*size p (magnitude v)+73+magnitude v)
  (fun v => install p (magnitude v) (initial v))

theorem patched (p : Table) (v : List Bool) :
    (encoding p).row v=install p (magnitude v) (initial v) := by
  apply Feedback.patched
  · intro i l
    rw [west _ _ _ _ l]
    have k (j : Nat) : Parity.period.read j=decide (j%2=0) := by
      have a : ∀ n : Fin Parity.period.bits.length,
          Parity.period.bits.get n=decide (n.val=0) := by decide
      exact a ⟨_,Nat.mod_lt j Parity.period.positive⟩
    rw [k,Wall.stripe]
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega
  intro i h
  rw [sites _ _ _ _ (by omega),decide_eq_false (by unfold tag;omega)]

theorem installed (p : Table) (w : Nat) (q : Label) :
    (encoding p).row (input w q)=install p w q := by
  rw [patched]
  simp [input,initial,magnitude,List.headD]

theorem realizes (p : Table) (w : Nat) (q : Label) :
    Halts (Two.step (program p)) (stopped (program p)) (entry w q) ↔
      Wall.detector.eventually ((encoding p).row (input w q)) := by
  rw [installed]
  exact (simulation p).correct (view (prepared p w q))

theorem oneSite (p : Table) (w : Nat) (i : Int) :
    (encoding p).row (input w (true,true)) i≠(encoding p).row (input w (true,false)) i ↔
      i=6*↑(size p w)+7 := by
  rw [installed,installed]
  let j := i-6*↑(size p w)
  change raw p w (true,true) j≠raw p w (true,false) j ↔ _
  by_cases l : 0≤j ∧ j<8
  · have h : ∀ k : Fin 8, (Five.packet (index (true,true))).testBit k.val ≠
        (Five.packet (index (true,false))).testBit k.val ↔ k.val=7 := by decide
    have a := h ⟨j.toNat,by omega⟩
    dsimp only at a
    rw [(prepared p w _).live.data _ (by omega),(prepared p w _).live.data _ (by omega),
      show (0:Int)+↑j.toNat=j by omega] at a
    rw [a];unfold j;omega
  have eq : raw p w (true,true) j=raw p w (true,false) j := by
    dsimp only [raw,marked,Device.seed]
    split
    · rfl
    split
    · rfl
    rw [if_neg (by omega),if_neg (by omega)]
  exact iff_of_false (fun h => h eq) (by unfold j at l;omega)

end Rule30.Two.RelayDigit
