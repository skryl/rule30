import Rule30.CouplerArchiveSocket

/-! The same three physical samples used by MARCH Vault work
after a warm-up and a scan of arbitrary duration. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def Safe (i : Int) (n : Nat) :=
  i+33*↑n< -45 ∧ (291-39*↑n+i)%143=235%143

def alarm (x : Row) := ∃t,pulse x 0 t

theorem exterior (h : Dock x n b) (j : Int) (l : j< -39-32*(n:Int)) :
    x j=bit (291-39*↑n+j) := by
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past h.1 j l]
  congr 1
  omega

theorem left (h : Dock x n b) (g : Safe i n) (j : Int) (l : j≤0) :
    view x i j=bit (235+j) := by
  rcases g with ⟨u,v⟩
  rw [view,exterior h _ (by omega)]
  exact same (by omega)

theorem leading (h : Dock x n b) (g : Safe i n) (l : t≤n+4) :
    run x t i=bit (291-39*↑n+39*↑t+i) :=
  Vault.untouched (exterior h) _ (by have := g.1;omega)

theorem quiet (h : Dock x n false) (g : Safe i n) (t : Nat) : ¬pulse x i t := by
  have w := g.2
  apply TrackFront.absent (q:=291-39*↑n) (by omega)
  intro u _
  by_cases l : u≤n+4
  · exact leading h g l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show n+4≤u by omega)
  rw [run_add,run_add,(Vault.shield h.1 h.2).background (by have := g.1;omega)]
  exact same (by omega)

theorem before (h : Dock x n b) (g : Safe i n) (l : t<n+2) : ¬pulse x i t := by
  have w := g.2
  apply TrackFront.absent (q:=291-39*↑n) (by omega)
  intro r m
  exact leading h g (t:=r) (by omega)

theorem ring (h : Dock x n true) (g : Safe i n) :
    First x i (n+(-65-2*i).toNat) := by
  have w := g.2
  have d := g.1
  obtain ⟨a,u⟩ := Vault.signal h.1 h.2
  obtain ⟨v,p,y,_⟩ := TrackFront.timed (T:=0) a (i:=i) (by omega) (by omega)
    (b:=-39+5) (by simpa [run] using a)
    (by simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero,u];decide) (by omega)
  simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero,u] at p
  have q : (-65-2*i).toNat=v := by omega
  rw [q]
  refine ⟨(TrackFront.shift y.1.1).mpr y.1,?_⟩
  intro j k
  by_cases o : j<n+2
  · exact before h g o
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show n≤j by omega)
  exact fun z=>y.2 t (by omega) ((TrackFront.shift (by omega)).mp z)

theorem outcome (h : Dock x n b) (g : Safe i n) : alarm (view x i) ↔ b=true := by
  cases b
  · exact ⟨fun ⟨t,r⟩=>(quiet h g t ((Vault.listener _).mp r)).elim,
      fun r=>by contradiction⟩
  exact ⟨fun _=>rfl,fun _=>⟨_,(Vault.listener _).mpr (ring h g).1⟩⟩

end Rule30.Coupler.Archive.Socket
