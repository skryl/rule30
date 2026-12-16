import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterLive

/-! An intervention on any generated middle bit changes the downstream letter, phase signal and stationary alarm for that flight. There is no earlier alarm during the edited segment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Door
variable {x : Row} {q : Bool} {k t : Nat}

theorem At.pilot (h : At x (3*↑k) q) (l : t≤6*k) :
    run x t 0=stock (0-3*↑k-3+3*↑t) := by
  let j := t/6
  let u := t%6
  have a := h.relay j
  have f : t=6*j+u := by unfold j u;omega
  have v : u<6 := by unfold u;omega
  rw [f,run_add]
  by_cases e : (u:Int)<3*↑k-3*↑j+2
  · rw [a.far (by omega)]
    exact cycle (by omega)
  have b : u=5 ∧ 3*(k:Int)-3*↑j=3 := by unfold j u at *;omega
  rw [b.2] at a
  have r := a.close
  rw [show (3:Int)-3=0 by rfl] at r
  rw [b.1,r,cycle (j:=9) (by omega)]
  rfl

theorem At.gap (h : At x (3*↑k) q) :
    (∀j<6*k+1,¬bell x j) ∧ (bell x (6*k+1) ↔ q=true) := by
  have g := h.endPoint (k:=k) (y:=0) (by omega)
  constructor
  · intro j e a
    by_cases u : j=6*k
    · have f := a.1
      rw [u,h.pilot (by omega),cycle (j:=12) (by omega)] at f
      contradiction
    have m := a
    rw [bell,h.pilot (by omega : j≤6*k),h.pilot (by omega : j+1≤6*k)] at m
    have z (r : Int) (t : r%3=0) : ¬(stock r=false ∧ stock (r+3)=false) := by
      let s : Fin 15 := ⟨(r%15).toNat,by omega⟩
      have v : (s.val:Int)=r%15 := by change (↑(r%15).toNat:Int)=_;omega
      rw [cycle (i:=r) (j:=↑s.val) (by omega),cycle (i:=r+3) (j:=↑s.val+3) (by omega)]
      exact (show ∀p : Fin 15,(p.val:Int)%3=0 →
        ¬(stock ↑p.val=false ∧ stock (↑p.val+3)=false) by decide +kernel) s (by omega)
    rw [show 0-3*(k:Int)-3+3*↑(j+1)=0-3*↑k-3+3*↑j+3 by omega] at m
    exact z _ (by omega) m
  rw [bell,show 6*k+1+1=6*k+2 by omega,run_add,run_add,g.pair.1,g.pair.2]
  simp
end Door

namespace Letter
open Door
variable {x : Row} {q : Bool} {n i k : Nat}

def edit (x : Row) (n i k : Nat) (b : Bool) :=
  overwrite (run x (pass i k)) (distance n k) b

theorem single (x : Row) (n i k : Nat) (b : Bool) {s : Int}
    (g : s≠distance n k+2) : edit x n i k b s=run x (pass i k) s := if_neg g

/-- Either voltage at the actual generated cell. All other cells at
the edit are preserved. No earlier pair fires on either station.
Nothing is asserted about the edited run after the two verdicts. -/
theorem control (h : SetUp x n i q) (u : k≤5*n) (b : Bool) :
    let y := edit x n i k b
    let t := 6*(5*n-k)
    pass i k+t=atTurn (n+i) ∧
    y (distance n k+2)=b ∧ run y t 2=b ∧
    (∀j<t,¬flash y 0 j) ∧ (flash y 0 t ↔ b=true) ∧
    (∀j<t+1,¬bell y j) ∧ (bell y (t+1) ↔ b=true) := by
  let y := edit x n i k b
  have e : At y (distance n k) b := (hand h k).edit b
  have m := e.live
  rw [show distance n k=3*↑(5*n-k) by unfold distance;omega] at e
  have p : 3*↑(5*n-k)=(0:Int)+3*↑(5*n-k) := by omega
  have f := (e.endPoint p).live
  rw [Int.zero_add] at f
  exact ⟨by unfold pass atTurn;omega,m,f,fun _ l => e.early p l,e.listen p,e.gap⟩

theorem carried (h : SetUp x n i q) (l : k<5*n) (b : Bool) :
    receive (edit x n i k b) 0 (6*(5*n-k))=reply b :=
  (signal ((hand h k).edit b) (k:=5*n-k) (y:=0)
    (by unfold distance;omega) (by omega)).2

end Letter

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
