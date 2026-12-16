import Rule30.TrackLyricChaseWave

/-! A single site read at each raw tick. Two residues of the eleven-tick
clock move the probe away from site two. Five consecutive ones force
the original adjacent pair at the first tick. A single zero is a report. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
set_option maxHeartbeats 800000

def needle (t : Nat) : Int := if t%11=0 then 1 else if t%11=5 then -1 else 2
def report (x : Row) (t : Nat) := run x t (needle t)=false
def lit (x : Row) (t n : Nat) := ∀s,t≤s → s≤t+n → run x s (needle s)=true

variable {x : Row} {t D : Nat} {b : Bool}

theorem expected (t : Nat) : bit (38+needle t+39*↑t)=true := by
  have e : ∀i : Fin 11,bit (38+needle i.val+39*↑i.val)=true := by decide +kernel
  have a := e ⟨t%11,by omega⟩
  simp only [needle,Nat.mod_mod] at a
  unfold needle
  rw [same (j:=38+(if t%11=0 then 1 else if t%11=5 then -1 else 2)+39*↑(t%11:Nat))
    (by omega)]
  exact a

theorem infer (h : run x t 2=true) :
    run x t 1=(!run x (t+1) 2) := by
  change _=(!localRule (run x t 1) (run x t 2) (run x t 3))
  simp [localRule,h]

theorem outside (a : run x t (-1)=true)
    (b : run x (t+1) 2=true) (c : run x (t+2) 2=true) (d : run x (t+3) 2=true) :
    run x t 1=false ∧ run x t 2=false := by
  have u := infer b
  have v := infer c
  rw [c] at u
  rw [d] at v
  change run x (t+1) 1=false at u
  change localRule (run x (t+1) 0) (run x (t+1) 1) (run x (t+1) 2)=false at v
  have z : run x (t+1) 0=true := by simpa [localRule,b] using v
  change localRule (run x t (-1)) (run x t 0) (run x t 1)=true at z
  have w : run x t 0=false ∧ run x t 1=false := by simpa [localRule,a] using z
  change localRule (run x t 0) (run x t 1) (run x t 2)=false at u
  exact ⟨w.2,by simpa [localRule,w.1,w.2] using u⟩

theorem regular (h : lit x t 3) (a : t%11=5) :
    run x t 1=false ∧ run x t 2=false := by
  apply outside
  · simpa [needle,a] using h t (by omega) (by omega)
  all_goals
    exact (show ∀s,t<s → s≤t+3 → run x s 2=true from by
      intro s l r
      have z : needle s=2 := by unfold needle;rw [if_neg (by omega),if_neg (by omega)]
      simpa [z] using h s (by omega) r) _ (by omega) (by omega)

theorem level (h : lit x t 3) : run x t 2=decide (t%11≠0 ∧ t%11≠5) := by
  by_cases a : t%11=5
  · simpa [a] using (regular h a).2
  by_cases c : t%11=0
  · have v : run x t 1=true := by simpa [needle,c] using h t (by omega) (by omega)
    have z : run x (t+1) 2=true := by
      simpa [needle,show (t+1)%11=1 by omega] using h (t+1) (by omega) (by omega)
    change localRule (run x t 1) (run x t 2) (run x t 3)=true at z
    have w : run x t 2=false ∧ run x t 3=false := by simpa [localRule,v] using z
    simpa [c] using w.1
  simpa [needle,a,c] using h t (by omega) (by omega)

theorem five (h : lit x t 4) :
    run x t 1=decide (t%11=0 ∨ t%11=4 ∨ t%11=10) ∧
    run x t 2=decide (t%11≠0 ∧ t%11≠5) := by
  have g : lit x t 3 := fun s l r => h s l (by omega)
  refine ⟨?_,level g⟩
  by_cases a : t%11=5
  · simpa [a] using (regular g a).1
  by_cases c : t%11=0
  · simpa [needle,c] using h t (by omega) (by omega)
  have y : run x t 2=true := by simp [level g,a,c]
  have f : lit x (t+1) 3 := fun s l r => h s (by omega) (by omega)
  rw [infer y,level f]
  by_cases e : t%11=4 ∨ t%11=10
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

theorem needleChange (h : monitor x t) : ∃s,t≤s ∧ s≤t+15 ∧ report x s := by
  apply Classical.byContradiction
  intro miss
  have g : lit x t 15 := by
    intro s l r
    cases z : run x s (needle s) with
    | false => exact False.elim (miss ⟨s,l,r,z⟩)
    | true => rfl
  have a := five (t:=t) (x:=x) (fun s l r => g s l (by omega))
  have b := five (t:=t+11) (x:=x) (fun s l r => g s (by omega) (by omega))
  simp only [Nat.add_mod_right] at b
  rcases h with u|u
  · exact u (a.1.trans b.1.symm)
  exact u (a.2.trans b.2.symm)

theorem reports (h : Cut.PulseAt (run x (D+9)) (-4) b) (u : Nat) :
    ∃t,D+u≤t ∧ t≤D+u+u/2+56 ∧ report x t := by
  obtain ⟨t,l,v,m⟩ := recurs h u
  obtain ⟨k,a,c,f⟩ := needleChange m
  exact ⟨k,by omega,by omega,f⟩

end Rule30.TrackLyric.Chase
