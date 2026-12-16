import Rule30.DoubleRelayBobbinTrackHeddlePaceTagPins

/-! Find the entire generated tape from one stream of enabled reads. Discard the initial 10 and stop at the first low following the third subsequent high. Neither the input nor a predicted length goes to the reader. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 2500000

def heard (x : Row) (i : Nat) := run x (11*i+1) 5
def past (x : Row) (n : Nat) := (List.range n).map (fun k => heard x (k+2))
def stop (w : List Bool) := w.count true=3 ∧ w.getLast?=some false
instance (w : List Bool) : Decidable (stop w) := by unfold stop;infer_instance
def model (v : Data) (n : Nat) :=
  (List.range n).map fun k => (head v (6+k)).getD false

variable (east : Row) (v : Data)

theorem allTicks (t : Nat) (b : Bool) :
    clock (run (board east v) t)=some b ↔
    ∃n,t=11*n+1 ∧ heard (board east v) n=b := by
  have g := enabled (held east v) t
  constructor
  · intro f
    have l : off (run (board east v) t)=false := by
      cases e : off (run (board east v) t) <;> simp_all [clock]
    have p := g.mp l
    refine ⟨t/11,by omega,?_⟩
    rw [heard,show 11*(t/11)+1=t by omega]
    simpa only [clock,l,Bool.false_eq_true,if_false,Option.some.injEq] using f
  rintro ⟨n,rfl,f⟩
  rw [clock,g.mpr (by omega)]
  exact congrArg some f

theorem frame :
    heard (board east v) 0=true ∧ heard (board east v) 1=false := by
  have h := held east v
  have a : contact (board east v) 0 :=
    (schedule east v 0 (Nat.zero_le _)).mpr ⟨0,by decide,rfl⟩
  have e (n : Nat) : heard (board east v) n=true ↔ contact (board east v) n := by
    rw [heard,run_add]
    exact port (h.cycle n)
  exact ⟨(e 0).mpr a,Bool.eq_false_iff.mpr (fun f => noNext h a ((e 1).mp f))⟩

theorem history (n : Nat) (l : n≤turn v 3) :
    past (board east v) n=model v n := by
  unfold past model
  apply List.map_congr_left
  intro i h
  have u := List.mem_range.mp h
  rw [complete east v i (by omega),raw,heard,atTick,show 11*(i+2)+1=23+11*i by omega]
  rfl

private theorem checked : ∀a b c : Bool,let w := digits a b c
    model w (turn w 3)=stream w ∧ ∀i : Fin 10,i.val≤turn w 3 →
    (stop (model w i.val) ↔ i.val=turn w 3) := by decide +kernel

theorem firstStop :
    let x := board east v
    past x (turn v 3)=stream v ∧
    ∀n≤turn v 3,stop (past x n) ↔ n=turn v 3 := by
  intro x
  have g := checked (v 0) (v 1) (v 2)
  rw [unpack] at g
  refine ⟨(history east v _ (Nat.le_refl _)).trans g.1,?_⟩
  intro n l
  have u := (bounds v 3).2
  unfold x
  rw [history east v n l]
  exact g.2 ⟨n,by omega⟩ l

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
