import Rule30.DoubleRelayBobbinTrackFlareEchoDiode

/-! A six-bit detector on the OR stream keeps reporting after one
physical Flare hit, even if it misses the beginning of the signal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

/-- The last five readings and the current reading enter the test. -/
def report (x : Row) (t : Nat) := 5≤t ∧ ¬good (run x (t-5))
def repeats (x : Row) := ∀cut,∃t≥cut,report x t

variable {x : Row} {n p t : Nat}

/-- Each additional valid reading forces another cell of row 17. -/
theorem extend (h : fits x p (24+n)) :
    ∀i : Int,-6-↑n≤i → i≤ -5 → run x 17 i=bit (12+39*↑(p+17)+i) := by
  induction n generalizing p x with
  | zero =>
    obtain ⟨a,b⟩ := recover h
    intro i l u
    rcases show i= -6 ∨ i= -5 by omega with rfl|rfl
    · exact a.trans (same (by omega))
    exact b.trans (same (by omega))
  | succ n ih =>
    have a := ih (x:=x) (p:=p) (fun j l => h _ (by omega))
    have b := ih (x:=run x 1) (p:=p+1) (h.later (by omega))
    intro i l u
    by_cases e : -6-↑n≤i
    · exact a i e u
    have g := b (i+1) (by omega) (by omega)
    rw [←run_add,show 1+17=17+1 by decide,run_add] at g
    change Rule30.step (run x 17) (i+1)=_ at g
    let r := 12+39*(↑(p+17):Int)
    change ∀i : Int,-6-↑n≤i → i≤ -5 → run x 17 i=bit (r+i) at a
    rw [Rule30.step,Int.add_sub_cancel,a (i+1) (by omega) (by omega),
      a (i+1+1) (by omega) (by omega),
      show 12+39*(↑(p+1+17):Int)+(i+1)=r+(i+1)+39 by unfold r;omega,←tick,
      show r+(i+1)-1=r+i by omega,show r+(i+1)+1=r+(i+1+1) by omega,
      localRule,localRule,Bool.xor_left_inj] at g
    exact g

/-- By the time the wave reaches the (k+1)st translated station, a
completely quiet interval would force the forbidden match there. -/
theorem echo (h : Armed x (site n)) (f : first x t) (k : Nat) :
    ∃u,t+26*k+14≤u ∧ u≤t+39*k+42 ∧ report x u := by
  apply Classical.byContradiction
  intro bad
  let s := t+26*k+9
  have g : ∀i≤19+(13*k+9),good (run (run x s) i) := by
    intro i l
    rw [←run_add]
    exact Classical.byContradiction fun e =>
      bad ⟨s+i+5,by unfold s;omega,by unfold s;omega,by
        rw [report,Nat.add_sub_cancel]
        exact ⟨by omega,e⟩⟩
  obtain ⟨p,m⟩ := locked g
  have y := extend (p:=p) (x:=run x s) (n:=13*k+9) (by
    rw [show 24+(13*k+9)=19+(13*k+9)+5 by omega];exact m)
  rw [←run_add,show s+17=t+26*(k+1) by unfold s;omega] at y
  let r := 12+39*(↑(p+17):Int)-13*↑(k+1)
  have g : Base (fun i => bit (r+i)) 2 (r+2) := fun i _ => by
    rw [show r+2+(i-2)=r+i by omega]
  apply g.quiet (by decide) (by unfold r;omega)
  have l := crossing h f (k+1)
  have z (i : Int) (a : -2≤i) (b : i≤1) :
      west (run x (t+26*(k+1))) (k+1) i=bit (r+i) := by
    rw [west,y _ (by omega) (by omega)]
    exact same (by unfold r;omega)
  unfold lit at l ⊢
  rw [z _ (by decide) (by decide),z _ (by decide) (by decide),
    z _ (by decide) (by decide),z _ (by decide) (by decide)] at l
  exact l

theorem gap (h : Armed x (site n)) (f : first x t) (s : Nat) :
    ∃u,t+s≤u ∧ u≤t+s+s/2+59 ∧ report x u := by
  obtain ⟨u,a,b,v⟩ := echo h f ((s+11)/26)
  exact ⟨u,by omega,by omega,v⟩

theorem after (h : Armed x (site n)) (f : first x t) : repeats x := by
  intro cut
  obtain ⟨u,l,_,z⟩ := echo h f cut
  exact ⟨u,by omega,z⟩

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
