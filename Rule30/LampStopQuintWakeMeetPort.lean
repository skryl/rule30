import Rule30.LampStopQuintWakeMeetContact

/-!
A common fixed receiver for an incoming two-bit pair. The left half
of the field at a later date determines its own earlier history far
enough west, even if no restrictions were imposed at the right end.
At the end of the three-tick report a second site gives equality.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control

theorem westernBit (h : West x j) (u : Nat) :
    x (j-1-↑u)=Beat.stock u := by
  have z : ∀i : Fin 60,tile.testBit (59-i.val)=Beat.bits.testBit i.val := by decide +kernel
  have e := h (u/60) (59-u%60) (by omega)
  rw [show j-60*(↑(u/60:Nat)+1)+↑(59-u%60:Nat)=j-1-↑u by omega] at e
  rw [e,Beat.stock,Stage.periodic]
  exact z ⟨u%60,by omega⟩

theorem earlier (h : West (run x r) (60*m)) (u : Nat) :
    x (60*↑m-16-5*↑r-↑u)=Beat.bar r u := by
  let s := 60*m+2*r+1
  let n := 3*r+2
  have z : drop (RingScan.steps (snapshot x s) r) n=Beat.stock := by
    funext j
    rw [drop,view _ _ _ _ (by unfold n;omega),
      show (↑s+↑r-↑(n+j:Nat):Int)=60*↑m-1-↑j by unfold n s;omega,westernBit h]
  have e := congrFun (Beat.recover z) u
  rwa [drop,snapshot,
    show ((↑s:Int)-↑(n+15+4*r+u:Nat))=60*↑m-16-5*↑r-↑u by unfold s n;omega] at e

structure Ready (x : Row) (r m : Nat) (b c : Bool) : Prop where
  atTime : Pair (run x r) (60*m) b c
  room : 5*r+16≤60*m
  clock : r%12=0

theorem Ready.common (h : Ready x r m b c) (l : j≤0) : x j=stock 0 j := by
  let u := 60*m-(5*r+16)+(-j).toNat
  have p := earlier h.atTime.1 u
  have a := h.room
  have d := h.clock
  have g : ∀i : Fin 60, Beat.bar 0 ((104-i.val)%60)=tile.testBit i.val := by decide +kernel
  rw [show 60*↑m-16-5*↑r-↑u=j by unfold u;omega,←Beat.rotate r,
    show r%3=0 by omega,Beat.bar,Stage.periodic,
    show u%60=(104-(j%60).toNat)%60 by unfold u;omega] at p
  rw [p,stock,Int.sub_zero]
  have v := g ⟨(j%60).toNat,by omega⟩
  rwa [Beat.bar,Stage.periodic,Nat.mod_mod] at v

theorem Ready.startup (h : Ready x r m b c) (l : t≤r) : run x t 0=Beat.normal t := by
  have f : West (run (run x t) (r-t)) (60*m) := by
    rw [←run_add,Nat.add_sub_of_le l];exact h.atTime.1
  let u := 60*m-(5*(r-t)+16)
  have a := h.room
  have d := h.clock
  have p := earlier f u
  rw [show (60*↑m-16-5*↑(r-t:Nat)-↑u:Int)=0 by unfold u;omega,
    Beat.phaseAt (m:=m) (by unfold u;omega)] at p
  rwa [Beat.normal,show (12-(r-t)%12)%12=t%12 by omega] at p

theorem Ready.quiet (h : Ready x r m b c) (l : t<r+180*m+6) : run x t 0=Beat.normal t := by
  by_cases u:t≤r
  · exact h.startup u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
  rw [run_add,h.atTime.quiet (by omega),Beat.normal,Beat.normal,
    show (r+k)%12=k%12 by have := h.clock;omega]

theorem test (h : Pair x 0 b c) : run x 6 64=Act.eval 9 b c := by
  have q : ∀b c, 70<span b c ∧ (layer (mark b c) 6).testBit 58=Act.eval 9 b c := by
    decide +kernel
  rw [show (64:Int)=0+↑(64:Nat) by omega,h.2.read (t:=6) (d:=64) (by decide) (q b c).1]
  exact (q b c).2

theorem Ready.read (h : Ready x r m b c) :
    Beat.Meter.First x (r+180*m+4) ∧ run x (r+180*m+6) 64=Act.eval 9 b c := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Nat.add_assoc]
    have g := h.atTime.first.1
    simpa only [Beat.sees,Beat.hit,←run_add,←Nat.add_assoc] using g
  · intro t l
    simp only [Beat.sees,Beat.hit]
    rw [h.quiet (by omega),h.quiet (by omega),h.quiet (by omega)]
    exact Beat.silent t
  rw [run_add,run_add]
  exact test h.atTime.arrival

end Rule30.LampStop.Quint.Wake.Meet
