import Rule30.PentaTollSwiftWakeStreamClock

/-!
One generated high cell and two fixed columns. With H pairs of
zeros immediately west of the cell, suppressing it changes a
reading in every interval [s, 2s-1] up to s = H. Both readings
are at the source or its immediate western neighbor. The original
orbit has no intervention. The comparison row isolates one bit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Center (Edge recover)
set_option Elab.async false
set_option maxHeartbeats 1800000

def Pulse (x : Row) (j : Int) (h : Nat) :=
  x j=true ∧ x (j+1)=true ∧ ∀ i,j-2*↑h≤i → i<j → x i=false

def station (x : Row) (j : Int) (s : Nat) :=
  (run x s j,run x s (j-1))

variable {x : Row} {j a : Int} {h : Nat}

theorem Pulse.immediate (e : Pulse x j h) (l : 0<h) :
    run x 2 j=false ∧ run (flip x j) 2 j=true := by
  have p := e.2.2 (j-1) (by omega) (by omega)
  have q := e.2.2 (j-2) (by omega) (by omega)
  rw [two,two]
  unfold flip
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl,
    if_neg (by omega),if_neg (by omega),p,q,e.1,e.2.1]
  exact ⟨rfl,rfl⟩

private theorem boundary (x : Row) (j : Int) (s : Nat)
    (b : ∀ i,j-2*↑s≤i → i<j → x i=false) :
    run x s (j-↑s)=x j := by
  induction s generalizing x j with
  | zero => simp [run]
  | succ s ih =>
    have low (i : Int) (l : j-2*↑(s+1:Nat)+1≤i) (r : i<j-1) :
        Rule30.step x i=false := by
      rw [Rule30.step,b _ (by omega) (by omega),b _ (by omega) (by omega),
        b _ (by omega) (by omega)]
      rfl
    have g := ih (Rule30.step x) (j-1) (fun i u v => low _ (by omega) v)
    have first : Rule30.step x (j-1)=x j := by
      rw [Rule30.step,b _ (by omega) (by omega),b _ (by omega) (by omega),Int.sub_add_cancel]
      simp [localRule]
    rw [show s+1=1+s by omega,run_add,show j-↑(1+s:Nat)=j-1-↑s by omega]
    exact g.trans first

theorem Pulse.west (e : Pulse x j h) (s : Nat) (l : s≤h) :
    run x s (j-↑s)=true ∧ run (flip x j) s (j-↑s)=false := by
  have g (i : Int) (u : j-2*↑s≤i) (v : i<j) := e.2.2 i (by omega) v
  have f (i : Int) (u : j-2*↑s≤i) (v : i<j) : flip x j i=false := by
    rw [(single x j).2 i (by omega),g i u v]
  rw [boundary x j s g,boundary (flip x j) j s f,flip,if_pos rfl,e.1]
  exact ⟨rfl,rfl⟩

theorem Pulse.echo (e : Pulse x j h) (s : Nat) (p : 0<s) (l : s≤h) :
    ∃ u,s≤u ∧ u<2*s ∧ station x j u≠station (flip x j) j u := by
  apply Classical.byContradiction
  intro no
  have g (t : Nat) (z : t≤s-1) :
      run (run x s) t j=run (run (flip x j) s) t j ∧
      run (run x s) t (j-1)=run (run (flip x j) s) t (j-1) := by
    rw [←run_add,←run_add,←Prod.mk.injEq]
    apply Classical.byContradiction
    exact fun q => no ⟨s+t,by omega,by omega,q⟩
  have d := recover g
  rw [show j-1-↑(s-1:Nat)=j-↑s by omega,(e.west s l).1,(e.west s l).2] at d
  contradiction

theorem leading (e : Edge x a) (t h : Nat) :
    Pulse (run x (t+1)) (a-↑(t+1:Nat)) h := by
  refine ⟨(e.after _).1,?_,fun i _ l => (e.after _).2 i l⟩
  rw [run,Rule30.step,show a-↑(t+1:Nat)+1=a-↑t by omega,
    (e.after _).2 _ (by omega),(e.after _).1]
  rfl

theorem permanent (e : Edge x a) (t : Nat) :
    let y := run x (t+1)
    let j := a-↑(t+1:Nat)
    run y 2 j=false ∧ run (flip y j) 2 j=true ∧
      ∀ s,0<s → ∃ u,s≤u ∧ u<2*s ∧ station y j u≠station (flip y j) j u := by
  exact ⟨((leading e t 1).immediate (by decide)).1,((leading e t 1).immediate (by decide)).2,
    fun s p => (leading e t s).echo s p (by omega)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
