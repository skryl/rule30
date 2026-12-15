import Rule30.CompassBellApertureSevenSoundPortPilotCompare

/-! A repeated active write on the raw orbit. At each of the
guaranteed comparisons, the gap writer pops a genuine one and
writes the gap back, even on a permanently silent input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
open Compass.Pulse (Word)
open Flare.Focus
open Watched.Control.Seven.Edge
open Latch

def layout (s : Nat) := encode fun w => slot program (width w+2) s w

theorem placed (s : Nat) (w : Word) : (layout s).row w=boardOf s w := by
  rw [layout,Pilot.placed,boardOf,installed]

theorem intrinsic (s h m n : Nat) :
    Sound.Failed ((layout s).row (pair h m n)) ↔ m≠n := by
  rw [placed,alarm]

theorem monotone (w : Word) {k d : Nat} (l : k≤d) :
    index program k w≤index program d w := by
  induction d with
  | zero => rw [show k=0 by omega];exact Nat.le_refl _
  | succ d ih =>
    rcases Nat.lt_or_eq_of_le l with a|rfl
    · apply Nat.le_trans (ih (by omega))
      unfold index
      rw [countStep]
      exact Nat.le_add_right _ _
    exact Nat.le_refl _

def address (w : Word) (k a : Nat) := index program k w+6*a+2

theorem before {w : Word} {k d a b : Nat}
    (g : result w k=(0,tape a b)) (l : k<d+2) :
    address w k a<index program (d+2) w := by
  apply Nat.lt_of_lt_of_le _ (monotone w (show k+1≤d+2 by omega))
  have q := countStep program w k
  change index program (k+1) w=index program k w+(endAt program k w).tape.length at q
  have u : (endAt program k w).tape=tape a b := congrArg Prod.snd g
  rw [q,u,size]
  unfold address
  omega

theorem atGap {w : Word} {k a b : Nat} (g : result w k=(0,tape a b)) :
    ∃v,(Path.state program w (address w k a)).tape=true::v ∧
      (Path.state program w (address w k a+1)).tape=v++gap := by
  let i := index program k w
  have r : i%12=0 := congrArg Prod.fst g
  have ih : Path.state program w i=Scan.state program (3*i) (tape a b) := by
    have z := (accurate program w k).state
    have u : (endAt program k w).tape=tape a b := congrArg Prod.snd g
    change Path.state program w i=Scan.state program (3*i) (endAt program k w).tape at z
    rwa [u] at z
  let pre := units a++[false,false]
  let rest := [false,false,false]++units b++stop
  have p : tape a b=pre++true::rest := by
    simp [tape,bar,pre,rest,gap,List.append_assoc]
  have size : pre.length=6*a+2 := by simp [pre,length]
  have c := Scan.reached program (3*i) pre (true::rest)
  have h : Path.state program w (address w k a)=
      Scan.state program (limit (3*i) pre) ((true::rest)++Scan.emitted program (3*i) pre) := by
    rw [show address w k a=i+pre.length by unfold address i;omega,Path.state,Path.plus]
    change iterateSource CTS.next (Path.state program w i) pre.length=_
    rw [ih,p]
    exact c
  have y : production program (limit (3*i) pre) true=gap := by
    have e : (phase program (limit (3*i) pre)).val=2 ∨
        (phase program (limit (3*i) pre)).val=8 := by
      change (3*i+3*pre.length)/3%12=2 ∨ (3*i+3*pre.length)/3%12=8
      omega
    unfold production
    rw [if_pos rfl]
    exact (show ∀j : Fin program.size,(j.val=2 ∨ j.val=8) → program.rules j=gap
      by decide +kernel) _ e
  rw [Path.successor,h,List.cons_append,Scan.advance,y]
  exact ⟨_,rfl,rfl⟩

theorem writer {w : Word} {k d a b : Nat} (g : result w k=(0,tape a b))
    (l : k<d+2) (s : Nat) :
    let i := address w k a
    let c := reader program (d+2) s w
    let u := Path.elapsed program w i
    c.P*u<date program (d+2) s w ∧
    ∃v t,c.parse (c.row u) (3*i) (true::v)=true ∧
      c.RawMove (Fast.shape program) (c.row u) t ∧
      u+t=Path.elapsed program w (i+1) ∧
      (Path.state program w (i+1)).tape=v++gap := by
  obtain ⟨v,f,e⟩ := atGap g
  obtain ⟨a,_,h,t,_,r,z,_⟩ := visit program _ s w (before g l)
  rw [f] at h
  exact ⟨a,v,t,h,(r _).mpr rfl,z,e⟩

theorem actual (s h m n : Nat) (a : 0<m+n) (k : Nat) (l : k≤h) :
    let w := pair h m n
    let i := address w k (2^(h-k)*m)
    let d := width w+2
    let c := reader program d s w
    let u := Path.elapsed program w i
    c.x=(layout s).row w ∧ c.P*u<date program d s w ∧
    ∃v t,c.parse (c.row u) (3*i) (true::v)=true ∧
      c.RawMove (Fast.shape program) (c.row u) t ∧
      u+t=Path.elapsed program w (i+1) ∧
      (Path.state program w (i+1)).tape=v++gap := by
  let w := pair h m n
  have h1 : h<width w := by
    have e : 2^h≤w.length/6 := by
      have q := Nat.mul_le_mul_left (2^h) (show 1≤m+n by omega)
      rw [Nat.mul_one,Nat.mul_add] at q
      unfold w pair
      rw [size]
      omega
    have b : w.length/6<2^width w := Nat.lt_log2_self
    exact Nat.lt_of_not_ge (fun x => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) x) e) b)
  have q := earlier m n (h-k) k
  rw [show k+(h-k)=h by omega] at q
  refine ⟨?_,writer q (d:=width w) (by omega) s⟩
  rw [placed,boardOf,installed]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
