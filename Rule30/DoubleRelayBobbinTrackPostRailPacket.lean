import Rule30.DoubleRelayBobbinTrackPostRailGap
import Rule30.PacketSpatial

/-! The complete horizontal 0110 needs exactly one more western
zero than the editable one-bit rail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Latch.Duo.East.Blank (bar)
open Diagonal.Packets.Spatial (cancel)
open Diagonal.Packets.Ground (right)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {x : Row} {a : Int} {d : Nat}

private theorem blank (n : Nat) : run (fun _ => false) n=fun _ => false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih];rfl

theorem outside (f : Packet x a d) : x (a-2*↑d-1)=false := by
  have g := clearance (packet f)
  have h := f d (Nat.le_refl _)
  simp only [bar,List.cons.injEq] at h
  apply cancel (q:=fun _ => false) (j:=0) (t:=d) (fun k l u => g _ (by omega) (by omega))
  rw [right,right,blank,show a-2*↑d-1+↑d=a-↑d-1 by omega,h.1]

theorem travels (seed : bar x 0 a=[false,true,true,false]) :
    Packet x a d ↔ ∀j,a-2*↑d-1≤j → j<a → x j=false := by
  constructor
  · intro f j l r
    by_cases u : j=a-2*↑d-1
    · rw [u,outside f]
    exact clearance (packet f) _ (by omega) r
  intro g m l
  induction m with
  | zero => simpa using seed
  | succ m ih =>
    have west (j : Int) (b : a-2*↑d-1+↑m≤j) (t : j<a-↑m) : run x m j=false := by
      have u : run x m j=run (fun _ => false) m j :=
        light_cone (fun _ l r => g _ (by omega) (by omega))
      rwa [blank] at u
    have e := ih (by omega)
    simp only [bar,List.cons.injEq] at e
    rw [bar,show a-↑(m+1:Nat)=a-↑m-1 by omega,Int.sub_add_cancel,
      show a-↑m-1+2=a-↑m+1 by omega,run]
    simp only [Rule30.step,localRule,Int.sub_add_cancel,Int.add_sub_cancel,
      west (a-↑m-1-1-1) (by omega) (by omega),west (a-↑m-1-1) (by omega) (by omega),
      e.1,e.2.1,e.2.2.1]
    rfl

theorem exact (q : Queue.Panel) {u r : Nat} (b : q.tap r<firstAt q u) (m d : Nat)
    (seed : bar (run q.e.seed (travel q u r m)) 0 (front q u r m)=[false,true,true,false]) :
    Packet (run q.e.seed (travel q u r m)) (front q u r m) d ↔
      2*↑(clock q u+d:Nat)+1<q.e.site-q.tap r := by
  rw [travels seed]
  obtain ⟨f,g⟩ := barrier q b m
  constructor
  · intro h
    by_cases a : 2*↑(clock q u+d:Nat)+1<q.e.site-q.tap r
    · exact a
    have e := h _ (show front q u r m-2*↑d-1≤q.tap r+↑(travel q u r m)
      by unfold front firstAt;omega) (by unfold front;omega)
    rw [f] at e;contradiction
  exact fun h j l a => g j (by unfold front firstAt at l;omega) a

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
