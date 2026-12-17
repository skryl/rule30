import Rule30.TrackLyricWestProbeHelm

/-! A physical capture interval inside one continuous run. Before
the second echo arrives the only branch is the positive report.
A terminal run never uses an arithmetic delay decoder at that visit. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

def enter (p : CTS.Program) (f : Nat → Pair) (b : Chain) (N T D : Nat) :=
  beginTime p N≤T-D ∧ D≤T ∧
    ∃v,process p f b N (T-D)=.active (.down D) (startAt v)

variable {p : CTS.Program} {f : Nat → Pair} {b v : Chain} {N t T D u s q d h H : Nat}

theorem first (f : Nat → Pair) (b : Chain) (l : t≤beginTime p N) :
    process p f b N t=load (startDelay p N) b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [process,if_pos (by omega),ih (by omega)]

theorem ongoing (f : Nat → Pair) (b : Chain) (l : beginTime p N≤t) :
    process p f b N (t+1)=advance p (f (t+1)) (process p f b N t) := by
  rw [process,if_neg (by omega)]

theorem stays (a : process p f b N s=.off) (l : s≤t) :
    process p f b N t=.off := by
  induction l with
  | refl => exact a
  | step _ ih => rw [process,ih];split <;> rfl

theorem unique (a : ring p f b N t) (e : ring p f b N u) : t=u := by
  rcases a with ⟨_,m,h⟩
  rcases e with ⟨_,n,g⟩
  by_cases r : t<u
  · exact False.elim (n (stays h (by omega)))
  by_cases k : u<t
  · exact False.elim (m (stays g (by omega)))
  omega

theorem cue (a : process p f b N s=load q v) (l : beginTime p N≤s) (m : fit q h) :
    enter p f b N (s+q) (3*2^h) := by
  obtain ⟨x,y⟩ := m
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨k,z⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt x)
  rw [z] at a y
  rw [show s+q-3*2^h=s+k by omega]
  clear z x
  induction k generalizing s v with
  | zero => exact ⟨v,by rw [Nat.add_zero,a,Nat.add_zero,load,if_pos (trigger h)]⟩
  | succ k ih =>
    have g : ¬armed (3*2^h+(k+1)) := silence (j:=h) ⟨by omega,by omega⟩
    have e : process p f b N (s+1)=load (3*2^h+k) (move none v) := by
      rw [ongoing f b l,a,load,if_neg g,advance,show 3*2^h+(k+1)-1=3*2^h+k by omega]
    rw [show s+(k+1)=s+1+k by omega]
    apply ih (s:=s+1) (v:=move none v) <;> first | exact e | omega

theorem progress (e : process p f b N (T-D)=.active (.down D) (startAt v))
    (l : beginTime p N≤T-D) (z : 0<D)
    (quiet : ∀i,0<i → i≤u → test (feed f T D) D i=false)
    (no : ∀i,D+lag D<i → i≤u → slow (feed f T D) D 0 i=false) :
    process p f b N (T-D+u)=state v (feed f T D) D u := by
  induction u with
  | zero => rw [Nat.add_zero,e,state,phase,if_pos z];rfl
  | succ u ih =>
    have a : (decide (D+lag D<u+1) && slow (feed f T D) D 0 (u+1))=false := by
      by_cases h : D+lag D<u+1
      · rw [no _ h (Nat.le_refl _),Bool.and_false]
      rw [decide_eq_false h,Bool.false_and]
    rw [←Nat.add_assoc,ongoing f b (by omega),
      ih (fun i p q => quiet i p (by omega)) (fun i p q => no i p (by omega))]
    change advance p (feed f T D u) _=_
    rw [stepAt _ _ _ _ z,response,quiet _ (Nat.succ_pos _) (Nat.le_refl _),a]
    rfl

theorem atEvent (e : process p f b N (T-D)=.active (.down D) (startAt v))
    (l : beginTime p N≤T-D) (z : 0<D) (m : 0<u)
    (quiet : ∀i,0<i → i<u → test (feed f T D) D i=false)
    (no : ∀i,D+lag D<i → i<u → slow (feed f T D) D 0 i=false) :
    process p f b N (T-D+u-1)≠.off ∧
    process p f b N (T-D+u)=response p v (feed f T D) D u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
  have k := progress (u:=r) e l z (fun i p q => quiet i p (by omega))
    (fun i p q => no i p (by omega))
  rw [show T-D+r.succ=T-D+r+1 by omega,Nat.add_sub_cancel,ongoing f b (by omega),k]
  exact ⟨by intro c;contradiction,stepAt _ _ _ _ z⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
