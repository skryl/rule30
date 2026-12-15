import Rule30.WatchHeadCanalDuplexCausal

/-! Replacing either physical operand by its complement has exactly
the response of the corresponding list of commands. The changed row
need not be prepared again, even for a fault arbitrarily far along. -/
namespace Rule30.Cable.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost)
open Dual.Guard (Pass Silent)
set_option maxRecDepth 4500

def Response (x : Row) (t : Nat) (v : Bool) :=
    (Prefix.alarm.eventually x ↔ v=true) ∧ ((∃i,lost x i) ↔ v=true) ∧
    (v=false → Silent x t)

variable {K t : Nat} {ps qs : Program} {p : Pair}

theorem changedResponse (h : t+(ps++p::qs).length=K) (j : Bool) (x : Row) :
    Response (flipCell (run (launch K t (ps++p::qs) x) (ticks ps))
      (site (station (point K t) ps) j)) (t+ticks ps)
      (x (point K t) && valid (ps++change p j::qs)) := by
  have l : t+(ps++change p j::qs).length=K := by
    simpa only [List.length_append,List.length_cons] using h
  have b : ticks (ps++change p j::qs)+lag t=ticks ps+(9+ticks qs+lag t) := by
    unfold ticks;rw [List.length_append,List.length_cons];omega
  have r := transfer l x
  have u := timeline l
  rw [b,←Nat.add_assoc] at u
  rw [launch,splice _ _ _ _ _ _ _ (capped h)]
  unfold Pass launch at r
  rw [b,run_add] at r
  obtain ⟨g,f⟩ := Cable.Latch.reportsPass r (by omega)
  refine ⟨g,f,?_⟩
  intro v
  rw [v] at r
  exact Dual.Guard.Pass.silent r u

end Rule30.Cable.Duplex

namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Cable.Duplex (Response station ticks read change valid act Pair Program)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem observe {ps qs : Program} {p : Pair} {i : Nat}
    (d : trials B xs n b=ps++p::qs) (s : ps.length=i) :
    let m := cell B xs n i
    let z := atTrial B xs n b i
    Cable.Duplex.read z m=p ∧ z m=((b || mode xs) && valid ps) ∧ run z 9 (m-7)=act p (z m) := by
  have h := timed B xs n b
  rw [d] at h
  have w := Cable.Duplex.vertical h (above B xs n b)
  dsimp only [station,ticks] at w
  rw [s,←point,held B xs n b a] at w
  have y : atTrial B xs n b i=run (sample B xs n b) (9*i) := run_add ..
  rw [atLaunch B xs n b a] at y
  rw [←d,←y] at w
  exact w

theorem replace {ps qs : Program} {p : Pair} {i : Nat}
    (d : trials B xs n b=ps++p::qs) (s : ps.length=i) (j : Bool) :
    Response (edited B xs n b i j) (time xs n+9*i)
      ((b || mode xs) && valid (ps++change p j::qs)) := by
  have h := timed B xs n b
  rw [d] at h
  have w := Cable.Duplex.changedResponse h j (above B xs n b)
  dsimp only [station,ticks] at w
  rw [s,←point,held B xs n b a,←d,←atLaunch B xs n b a] at w
  rw [moment B xs n a] at w
  rw [edited,atTrial,run_add]
  exact w

theorem essential (i : Nat) (l : i<count B xs n) (j : Bool) :
    Silent (edited B xs n true i j) (time xs n+9*i) := by
  obtain ⟨ps,qs,g,_,e⟩ := Cable.Duplex.split (segment xs n false) l
  have h := timed B xs n true
  rw [identical,e] at h
  have w := Cable.Duplex.kill h rfl j (above B xs n true)
  dsimp only [station,ticks] at w
  rw [g,←point,←e,←identical,←atLaunch B xs n true a] at w
  rw [moment B xs n a] at w
  rw [edited,atTrial,run_add]
  exact w

theorem vertical (i : Nat) (l : i<count B xs n) :
    let m := cell B xs n i
    let z := atTrial B xs n true i
    let d := (segment xs n false)[i]?.getD false
    Cable.Duplex.read z m=(d,d) ∧ z m=true ∧ run z 9 (m-7)=true := by
  obtain ⟨ps,qs,g,v,e⟩ := Cable.Duplex.split (segment xs n false) l
  have h := observe B xs n true a ((identical B xs n).trans e) g
  dsimp only at *
  rw [v,Bool.and_true,Bool.true_or] at h
  exact ⟨h.1,h.2.1,by rw [h.2.2,h.2.1,act,beq_self_eq_true,Bool.and_true]⟩

end Rule30.SparseTag.Tide.Duplex.Challenge
