import Rule30.CouplerCorridorEcho

/-! The one-column clock runs through actual third-sweep decisions.
Each possible terminal route is delayed beyond them. The statement
places no interpretation on a later data low. -/
namespace Rule30.Coupler.Corridor.Bobbin
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

open Column.Heartbeat (lost high)
open Resend (opened)

theorem period : q.P=2^74 := by
  have v (m : Nat) (a : 8192≤m) (b : m<16384) : m.log2=13 := by
    have x : m.log2<13 ↔ m<2^13 := Nat.log2_lt (by omega : m≠0)
    have y : m.log2<14 ↔ m<2^14 := Nat.log2_lt (by omega : m≠0)
    have l : ¬m.log2<13 := fun g => Nat.not_lt_of_ge a (x.mp g)
    have u : m.log2<14 := y.mpr b
    omega
  have z : Queue.width source=14 := by
    change [Nat.log2 9363,Nat.log2 9426,Nat.log2 9370,Nat.log2 2,
      Nat.log2 9938].foldr Nat.max 0+1=14
    rw [v _ (by decide) (by decide),v _ (by decide) (by decide),
      v _ (by decide) (by decide),v 9938 (by decide) (by decide),
      show Nat.log2 2=1 from Nat.log2_two_pow (n:=1)]
    decide
  change Tally.period (Queue.data source).length*2^4=2^74
  rw [Queue.data,List.length_ofFn,z]
  decide

theorem scale (n : Nat) : depth n=2^(60*n+77) := by
  rw [depth,period,←Nat.pow_add,show 74+(60*n+3)=60*n+77 by omega]

variable (u : Word)

theorem alignment : Key.Profile (run (row u) (length (depth u.length)))
    (edge (depth u.length)) 2 ∧ ∀ i : Nat,
    run (row u) (length (depth u.length)) (edge (depth u.length)+17+↑i)=
      run (supply u) (length (depth u.length)) (edge (depth u.length)+17+↑i) :=
  ⟨target .., fun _ => keeps _ _ _ _ (by unfold splice;omega)⟩

theorem safe (t : Nat) (h : t≤2*depth u.length) :
    run (row u) t 2=high 0 t ∧ ¬lost (row u) t ∧ ¬lit (run (row u) t) ∧
    ¬Key.event (run (row u) t) := by
  have d := room u.length
  have r (v : Nat) (e : v≤t) : run (row u) v 2=high 0 v :=
    Column.before (span u).start.ready.armed (fun _ _ => (span u).early (by omega))
  refine ⟨r t (Nat.le_refl _),?_,(span u).early (by omega),
    noKey _ _ _ (by unfold length;omega)⟩
  rintro ⟨l,p,w⟩
  rw [r t (by omega),Column.Heartbeat.prior 0 l,←r (t-11) (by omega),p] at w
  contradiction

theorem later (k t : Nat) (p : Chain (row u) 0 k t)
    (o : ¬Neutral (run (row u) t) (0+k)) :
    5*depth u.length<k ∧ moment u (third u)<t ∧
    ∀ i<third u,∀ r≤2^(15*u.length),replayAt u i r<t := by
  have d := room u.length
  obtain ⟨a,b⟩ := (span u).late p o
  refine ⟨a,by have := enough u;omega,?_⟩
  intro i v r g
  have := early u i v r g
  omega

theorem signal :
    Column.detects (code.row u) ↔
      ∃ k t,5*depth u.length<k ∧ moment u (third u)<t ∧
        Chain (row u) 0 k t ∧ ∃ j≤6,opened (run (row u) t) (site (0+k)) j ∧
        ∃ i≥j,Resend.data (run (row u) t) (site (0+k)) i := by
  rw [encoded,Resend.Rise.route (span u).start]
  constructor
  · rintro ⟨k,t,p,j,b,g,v⟩
    have a := later u k t p (fun w => (w j b).1 g)
    exact ⟨k,t,a.1,a.2.1,p,j,b,g,v⟩
  rintro ⟨k,t,_,_,p,g⟩
  exact ⟨k,t,p,g⟩

theorem gateway :
    let d := depth u.length
    let k := 5*d
    let t := 29*k
    (∀ p,¬Base (row u) (site k) p) ∧
    Chain (row u) 0 k t ∧ Port.Rest (run (row u) t) (site k) ∧
    Neutral (run (row u) t) k ∧
    moment u (third u)<t ∧
    (mount u).clock.State (config source (load u) (third u))
      (fun j => run (row u) (moment u (third u))
        (origin u.length+j+↑(moment u (third u)))) := by
  have d := room u.length
  obtain ⟨a,b,c,e⟩ := fresh (supply u) (depth u.length) (5*depth u.length)
    (29*(5*depth u.length)) (by omega) (by omega) (by omega) (by omega)
    (by unfold phaseAt;omega)
  exact ⟨a,b,c,e,by have := enough u;omega,correct u _ (throughout u)⟩

end Rule30.Coupler.Corridor.Bobbin
