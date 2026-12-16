import Rule30.CompassQueueFlareDuplexBoard

/-!
At the beginning of every live round the complete current word
is available on a fixed stationary panel. On every command,
one of two columns supplies the literal head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
open Mill (Word)
set_option Elab.async false

def panel (x : Row) : Word :=
  if x 41 then [x 25,x 41,!x 47,x 26] else [x 25]

def scan (a b : Bool) (j : Nat) := run (board a b) (stamp j) (reader j)
def current (a b : Bool) (r : Nat) := panel (run (board a b) (44*r+5))

variable {a b : Bool} {j r : Nat}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem headsTable : ∀ a b : Bool,∀ i : Fin 17,
    (source a b i.val).tape≠[] →
      (source a b i.val).tape.head?=some (raw a b (stamp i.val) (reader i.val)) := by
  decide +kernel

theorem scanPeriod (r j : Nat) : scan true true (8*r+j)=scan true true j := by
  rw [scan,scan,later,sameReader,run_add,returns]

private theorem early (u : j<17) (e : ¬CTS.halted (source a b j)) :
    (source a b j).tape.head?=some (scan a b j) := by
  have bounds : ∀ i : Fin 17,stamp i.val≤94 ∧ 2≤reader i.val ∧ reader i.val≤48 := by decide
  have g := bounds ⟨j,u⟩
  rw [scan,sample a b g.1 g.2.1 g.2.2]
  exact headsTable a b ⟨j,u⟩ e

theorem heads (e : ¬CTS.halted (source a b j)) :
    (source a b j).tape.head?=some (scan a b j) := by
  by_cases l : j<17
  · exact early l e
  have g : a=true ∧ b=true := by
    by_cases z : (a && b)=false
    · exact False.elim (e ((halted ..).mpr ⟨z,by unfold endStep;split <;> omega⟩))
    simpa using z
  obtain ⟨rfl,rfl⟩ := g
  rw [show j=8*(j/8)+j%8 by omega,repeats,scanPeriod]
  exact early (by omega) (productive _)

theorem headSites (j : Nat) : reader j=25 ∨ reader j=41 := by unfold reader;split <;> simp

set_option maxRecDepth 4096 in
private theorem panelTable : ∀ a b : Bool,∀ i : Fin 3,
    (source a b (8*i.val)).tape≠[] →
    panel (raw a b (44*i.val+5))=(source a b (8*i.val)).tape := by decide +kernel

theorem original (a b : Bool) : current a b 0=tape a b := by
  have f := panelTable a b ⟨0,by decide⟩ (by change tape a b≠[];simp [tape])
  change panel (run (board a b) 5)=tape a b
  change panel (raw a b 5)=tape a b at f
  simp only [panel,sample _ _ (show 5≤94 by decide) (show 2≤41 by decide) (by decide),
    sample _ _ (show 5≤94 by decide) (show 2≤25 by decide) (by decide),
    sample _ _ (show 5≤94 by decide) (show 2≤47 by decide) (by decide),
    sample _ _ (show 5≤94 by decide) (show 2≤26 by decide) (by decide)]
  exact f

theorem queue (e : ¬CTS.halted (source a b (8*r))) :
    current a b r=(source a b (8*r)).tape := by
  by_cases u : r<3
  · have g := panelTable a b ⟨r,u⟩ e
    have s {j : Int} := sample (j:=j) a b (show 44*r+5≤94 by omega)
    rw [current,panel,s (j:=41) (by decide) (by decide),s (j:=25) (by decide) (by decide),
      s (j:=47) (by decide) (by decide),s (j:=26) (by decide) (by decide)]
    exact g
  have g : a=true ∧ b=true := by
    by_cases z : (a && b)=false
    · exact False.elim (e ((halted ..).mpr ⟨z,by unfold endStep;split <;> omega⟩))
    simpa using z
  obtain ⟨rfl,rfl⟩ := g
  rw [returned,current,run_add,returns]
  exact original true true

theorem fresh (e : ¬CTS.halted (source a b (8*r))) (u : 0<r) :
    current a b r=(writes a b (8*r)).drop (8*r-4) := by rw [generated _ _ (by omega),queue e]

theorem twice :
    current true false 0=tape true false ∧
    current true false 1=tape false true ∧
    current true false 2=[false] ∧
    scan true false 8=false ∧ scan true false 16=false := by
  have a : ¬CTS.halted (source true false 8) := by rw [halted];decide
  have b : ¬CTS.halted (source true false 16) := by rw [halted];decide
  refine ⟨original ..,queue (r:=1) a,queue (r:=2) b,?_,?_⟩
  · exact Option.some.inj (heads a).symm
  exact Option.some.inj (heads b).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
