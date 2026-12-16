import Rule30.DoubleRelayBobbinTrackPulseCountChart

/-! Induction on physical ticks. Before using any low control bit,
the earlier history suffices to verify the entire receiving aperture. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock)
set_option Elab.async false
variable {x : Row} {w : Stock} {q : Pair} {n u : Nat}
variable (g : (plan w).Installed x) (f : Edits) (a : w n=some q)
include g

theorem actual (t : Nat) : (plan w).West (trace w x f t) t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => exact g.1
    | succ t =>
      apply (ih t (by omega)).next _ (lower w x f t)
      intro z
      obtain ⟨i,p,j,b,k,rfl⟩ := (active w _).mp z
      have l := smallPulse k
      have r := known (x:=x) f b j (by omega) (fun s e => (ih s (by omega)).center)
      exact (r 0 (by omega)).symm.trans (testAt k (f i)).1

theorem receive (t : Nat) : trace w x f t 0=(plan w).clock t := (actual g f t).center

include a

theorem window (j : Nat) (l : j≤99) :
    Packet.Has (trace w x f (start n+j)) 1 (100-j) (coil q (f n) j) :=
  known f a j l (fun s _ => receive g f s)

theorem atLow (k : pulse q u) :
    trace w x f (start n+u) 1=false ∧ trace w x f (start n+u) 2=high q (f n) u := by
  have l := smallPulse k
  have r := window g f a u (by omega)
  exact ⟨(r 0 (by omega)).symm.trans (testAt k (f n)).1,
    (r 1 (by omega)).symm.trans (testAt k (f n)).2⟩

theorem before (j : Nat) (l : j≤95) :
    Packet.Has (step (trace w x f (start n+j))) 1 (100-j-1)
      (advanceAt q j (coil q (f n) j)) :=
  tick (window g f a j (by omega)) ((receive g f _).trans (clock a (by omega)))

theorem pins :
    let X := trace w x f
    step (X (start n+45)) 3=q.1 ∧ step (X (start n+74)) 4=q.2 ∧
    X (start n+46) 3=(payload (f n) q).1 ∧ X (start n+75) 4=(payload (f n) q).2 ∧
    X (start n+47) 2=(payload (f n) q).1 := by
  obtain ⟨r,s,t,u,v,_⟩ := (chart q (f n)).2
  exact ⟨(before g f a 45 (by decide) 2 (by decide)).symm.trans r,
    (before g f a 74 (by decide) 3 (by decide)).symm.trans s,
    (window g f a 46 (by decide) 2 (by decide)).symm.trans t,
    (window g f a 75 (by decide) 3 (by decide)).symm.trans u,
    (window g f a 47 (by decide) 1 (by decide)).symm.trans v⟩

theorem generated :
    run x (start n+46) 3=q.1 ∧ run x (start n+75) 4=q.2 := by
  have z := pins g clean a
  dsimp only at z
  rw [ordinary] at z
  exact ⟨z.2.2.1,z.2.2.2.1⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
