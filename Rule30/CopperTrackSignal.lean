import Rule30.CopperTrackInstall

/-! Literal rank array at the first date, collision between the next two ranks at the later date and a packet before the following command. -/
namespace Rule30.Copper.Track.Fixture
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)
variable (z₀ : Fixture)
theorem rayPosition {i : Int} {j t : Nat}
    (h : Rightmost (frame (frame (seed z₀) t) (period z₀*2^j))
      (frame (seed z₀) t) i) :
    (sender z₀).tap j=i := by
  have f := Ruler.front ((sender z₀).change j) t
  change Rightmost (frame (frame (seed z₀) (period z₀*101*2^j)) t) _ _ at f
  rw [←Ruler.add,Nat.add_comm,Ruler.add,Nat.mul_comm (period z₀),Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (by decide : 101%2=1))

theorem raw (u v : Word) (d : Bool) (e : z₀.path=u++d::v) :
    let c := sender z₀
    let k := z₀.index
    let r := c.tap (k+1+u.length)
    origin z₀<r ∧ c.row (strobe z₀ k) r=d := by
  have h := Atlas.rank (sample z₀) u v d
  rw [←e] at h
  let j := z₀.index+1+u.length
  let r := Atlas.depth (bank (sample z₀) u) (d::v)
  let a₀ := origin z₀
  have l : 0<r := h.1
  have f : Rightmost (frame (stage z₀).x (period z₀*2^j)) (stage z₀).x ↑r := by
    rw [show period z₀*2^j=(sample z₀).period*2^u.length by
      unfold j;rw [Nat.pow_add,←Nat.mul_assoc];rfl]
    exact h.2.2
  have y : (sender z₀).tap j=↑r-(-a₀) := by
    apply rayPosition z₀ (t:=book z₀)
    apply GuardMeet.transfer (shiftFlip f (-a₀))
    intro i k
    rw [old z₀ _ (show a₀<i by omega),Copper.place,
      show -a₀+i=i-a₀ by omega]
  change a₀<(sender z₀).tap j ∧
    frame (seed z₀) (book z₀) ((sender z₀).tap j)=d
  rw [y,old z₀ _ (show a₀<↑r-(-a₀) by omega),
    show (↑r:Int)-(-a₀)-origin z₀=↑r by change (↑r:Int)-(-a₀)-a₀=↑r;omega]
  exact ⟨by omega,h.2.1⟩

theorem firstBank :
    let c := sender z₀
    let k := z₀.index
    let t := strobe z₀ k
    parse c (rawSize z₀) (c.row t) k (state z₀.prog z₀.input k).tape=true ∧
    ∀ u v d, z₀.path=u++d::v → c.row t (c.tap (k+1+u.length))=d := by
  have h := (advance z₀ (z₀.index)
    (fun i l => z₀.ready i (by unfold send;omega))).2.1
  exact ⟨h,fun u v d e => (raw z₀ u v d e).2⟩

theorem position {i : Int} {j : Nat}
    (h : Rightmost (frame ((layout z₀).board z₀.a z₀.b) (period z₀*2^j))
      ((layout z₀).board z₀.a z₀.b) i) :
    (sender z₀).tap j+↑(tick z₀)=i := by
  let s := layout z₀
  have f := ((sender z₀).change j).after (tick z₀)
  change Rightmost (run (frame (s.seed z₀.a z₀.b) (period z₀*101*2^j)) s.time)
    (run (s.seed z₀.a z₀.b) s.time) _ at f
  rw [Fuse.shifted,s.installed,Nat.mul_comm (period z₀),Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (by decide : 101%2=1))

theorem ranks :
    let c := sender z₀
    let s := layout z₀
    let t := tick z₀
    c.tap (z₀.send+1)+↑t=s.upper z₀.a ∧ c.tap (z₀.send+2)+↑t=s.lower z₀.a := by
  let s := layout z₀
  have h := s.both z₀.a z₀.b
  have f : s.c.period=period z₀*2^(z₀.send+1) := speed z₀
  refine ⟨position z₀ ?_,position z₀ ?_⟩
  · rw [←f];exact h.1
  rw [Nat.pow_succ 2 (z₀.send+1),←Nat.mul_assoc,Nat.mul_two,←f]
  exact h.2

theorem joint :
    let c := sender z₀
    let j := z₀.send
    let y := c.row (strobe z₀ j)
    parse c (rawSize z₀) y j (z₀.choice)=true ∧
      y (c.tap (j+1))=z₀.a ∧ y (c.tap (j+2))=(!z₀.b) := by
  have h := (advance z₀ _ (z₀.ready)).2.1
  rw [actual] at h
  refine ⟨h,?_⟩
  change run (seed z₀) (tick z₀)
      ((sender z₀).tap (z₀.send+1)+↑(tick z₀))=z₀.a ∧
    run (seed z₀) (tick z₀)
      ((sender z₀).tap (z₀.send+2)+↑(tick z₀))=(!z₀.b)
  rw [(ranks z₀).1,(ranks z₀).2]
  exact (layout z₀).pins z₀.a z₀.b


open Dart (flight distance latency upperPin lowerPin ordinary)
def delay := flight ((layout z₀).g z₀.a)
def emitted := tick z₀+delay z₀+latency ((layout z₀).g z₀.a)

theorem across (u : Bool) (t : Nat) (l : t≤delay z₀) :
    let x := (layout z₀).takeoff z₀.a z₀.b u
    run x t ((layout z₀).upper z₀.a-↑t)=u ∧ run x t ((layout z₀).lower z₀.a+↑t)=(!z₀.b) := by
  let s := layout z₀
  dsimp only
  rw [Dart.Socket.departureAt,Copper.translate,Copper.translate]
  have h : s.base z₀.a+(s.upper z₀.a-↑t)=0-↑t := by unfold Dart.Socket.upper;omega
  have g : s.base z₀.a+(s.lower z₀.a+↑t)=0-↑(distance s.c z₀.a)+↑t := by
    unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.g;omega
  rw [h,g]
  exact ⟨upperPin s.c z₀.a z₀.b u t l,lowerPin s.c z₀.a z₀.b u t l⟩

theorem trail (t : Nat) (l : t≤delay z₀) :
    let x := run (seed z₀) (tick z₀+t)
    let c := sender z₀
    let v := tick z₀
    x (c.tap (z₀.send+1)+↑v-↑t)=z₀.a ∧ x (c.tap (z₀.send+2)+↑v+↑t)=(!z₀.b) := by
  have u := across z₀ z₀.a t l
  have z : (layout z₀).takeoff z₀.a z₀.b z₀.a=run (seed z₀) (tick z₀) := by
    rw [Dart.Socket.departureAt,Dart.ordinary]
    exact ((layout z₀).installed z₀.a z₀.b).symm
  dsimp only at u ⊢
  rw [z,←run_add] at u
  rwa [(ranks z₀).1,(ranks z₀).2]

theorem packet (e : active z₀.a z₀.b) :
    let s := layout z₀
    let x := seed z₀
    let d := (41:Int)*↑(links z₀)
    trace (run x (tick z₀+delay z₀)) d 2 (latency (s.g z₀.a)) ∧
      Queue.Tower.Sentry.Canal.Pulse (run x (emitted z₀)) d := by
  let s := layout z₀
  obtain ⟨u,v⟩ := Dart.send (s.mounted z₀.a z₀.b) (s.positive z₀.a) e
  rw [←run_add] at v
  exact ⟨u,v⟩


theorem sourceTime : emitted z₀<time z₀ (z₀.send+1) := by
  let k := z₀.send
  let v := z₀.b::z₀.rest
  obtain ⟨_,f,t,_,mv,d,_⟩ := advance z₀ k (z₀.ready)
  rw [show (state z₀.prog z₀.input k).tape=z₀.a::v from z₀.actual] at f
  have e : t=Queue.Binary.cost (z₀.prog) k z₀.a v := by
    apply Eq.symm
    apply (mv _).mp
    refine ⟨k,z₀.a,v,?_,(Queue.Binary.duration _ (table z₀) ..).symm⟩
    rw [Queue.Fast.shape,Queue.Fast.size];exact f
  have q : 2^k≤t := by rw [e,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
  have q₁ := Nat.mul_le_mul_left (stride z₀) q
  have q₂ : 0<period z₀*2^k := Nat.mul_pos (positive z₀) (Nat.two_pow_pos _)
  have q₃ : stride z₀*2^k=101*(period z₀*2^k) := by
    rw [stride,Nat.mul_comm (period z₀),Nat.mul_assoc]
  have j : delay z₀≤2*(period z₀*2^(k+1)) := by
    have y : (layout z₀).g z₀.a≤4*(stage z₀).period :=
      (Dart.range (target z₀) z₀.a).2
    rw [speed] at y
    change (layout z₀).g z₀.a≤4*(period z₀*2^(k+1)) at y
    unfold delay flight;omega
  rw [Nat.pow_succ,←Nat.mul_assoc (period z₀)] at j
  change strobe z₀ k+t=strobe z₀ (k+1) at d
  change tick z₀+delay z₀+latency ((layout z₀).g z₀.a)<time z₀ (k+1)
  rw [tick,time,time,←d,Nat.mul_add]
  change stride z₀*strobe z₀ k+_+_ < _
  unfold latency;split <;> omega

end Rule30.Copper.Track.Fixture
