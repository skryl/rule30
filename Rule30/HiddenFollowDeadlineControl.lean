import Rule30.HiddenFollowDeadlineProgram

/-!
Causal test for a computed zero bit. Change just its sampled cell
and keep every remaining plate, slot and receiver unchanged. The
new arrival delay and the complete subsequent program follow the
trial value. The ordinary execution uses no such intervention.
-/
namespace Rule30.HiddenFollow.Phase.Deadline.Block
open HiddenTile
open HiddenTile.Fir (view)
open Tally (Section)
open Grid.Revisit.PhaseCounter
open Bridge (Arrival)
open Ruler (frame)

def edit (x : Row) (j : Int) (e : Bool) := Relay.put (run x 1040) (j-373) e

variable {x y w : Row} {j : Int} {b : Block} {d e : Bool}

theorem On.resume (h : b.On x j) (v : Input x j d) (g : Tap.Core y (j-1932) e)
    (u : ∀i,i<j-1932 → frame x 1040 i=y i) :
    Arrival y (j-↑b.width) (b.phase+1040) State.low (b.cost-1040+34*b.count e) := by
  obtain ⟨m,r,c⟩ := h
  rw [Tally.Placed,Tally.Placed] at r
  have a := Section.pass r.1 (send m v) rfl
  have f := Section.pass r.2.1 a (head b.op d).1
  have p : time d+Section.sample.cost (dest d)=1040+Tap.delay d := by cases d <;> decide
  have k := (r.2.1.wait (t:=1040) (fun i l => a.1 i (by omega))).rephase
    (q:=531) (by decide)
  have z : 1040≤time d+Section.sample.cost (dest d)+
      (Section.panel b.op).cost (Section.sample.dest (dest d)) := by omega
  have e1 : j-738-↑Section.sample.size=j-1932 := by change j-738-↑(1194:Nat)=_;omega
  have e2 : j-1932-↑(Section.panel b.op).size=j-5721 := by change j-1932-↑(3789:Nat)=_;omega
  rw [e1] at k
  rw [e1,e2] at f
  have tail := (c.wait (t:=1040) (fun i l => f.1 i (by omega))).rephase (q:=550) (by decide)
  have w : (Section.panel b.op).On y (j-1932) 531 := by
    intro i l
    rw [←u _ (by omega)]
    exact k i l
  have live : Arrival y (j-1932) 531 (Tap.out e) (Tap.delay e) :=
    ⟨g.exit.2,g.exit.1,by cases e <;> decide⟩
  have o : Section.sample.dest (dest e)=Tap.out e := by cases e <;> decide
  have l := (head b.op e).1
  rw [o] at l
  have q := Section.pass w live l
  rw [e2,←o] at q
  have last := q.go (tail.congr (fun i s => u i (by omega)))
  obtain ⟨ww,ll,yy,tt⟩ := effects b e
  unfold ticks at tt
  have eq : time e+Section.sample.cost (dest e)=1040+Tap.delay e := by cases e <;> decide
  have low : 1040≤b.cost := by unfold cost;omega
  rw [ww,ll,show (Section.panel b.op).dest (Section.sample.dest (dest e))=out b.op e by rfl,
    yy,show j-5721-↑(3705+11472*b.data.length:Nat)=j-↑b.width by unfold width;omega] at last
  have a1 : b.cost-1040+34*b.count e=
      Tap.delay e+(Section.panel b.op).cost (Section.sample.dest (dest e))+
      elapsed (out b.op e) b.commands := by omega
  rw [a1]
  refine ⟨?_,last.2.1,by rw [←a1];unfold phase cost;change _=18%34;omega⟩
  intro i g
  exact (last.1 i g).rephase (by change (531+19+_+_)%34=_;unfold phase;omega)

theorem On.trial (h : b.On x j) (v : Input x j d) (e : Bool) :
    Arrival (edit x j e) (j-↑b.width+1040) (b.phase+1040) State.low
      (b.cost-1040+34*b.count e) := by
  have a := (sample h.1 v h.2.1.1).write e
  have eq : Relay.put (frame x 1040) (j-1932+519) e=view (edit x j e) 1040 := by
    funext i
    rw [edit,view,Relay.put,Relay.put,frame]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega),show i+↑(1040:Nat)=1040+i by omega]
  rw [eq] at a
  have r := h.resume v a (by
    intro i l
    rw [←eq,Relay.put,if_neg (by omega)])
  have z (t n : Nat) : frame (view (edit x j e) 1040) t (j-↑b.width+↑n)=
      frame (edit x j e) t (j-↑b.width+1040+↑n) := by
    rw [Tap.plane,view,show 1040+(j-↑b.width+↑n)=j-↑b.width+1040+↑n by omega]
  refine ⟨?_,fun i l => by rw [←z];exact r.2.1 i l,r.2.2⟩
  intro i l
  obtain ⟨q,g,f⟩ := r.1 _ l
  exact ⟨q,fun n m => by rw [←z];exact g n m,f⟩

theorem trial (h : ∀i,i<j → x i=b.load j w i) (v : Input x j d) (e : Bool) :
    let y := run (edit x j e) (b.cost-1040)
    Input y (b.port j) (b.answer e) ∧ ∀i,i<b.port j → y i=w i := by
  have q := (placed h).1
  have f := q.trial v e
  have k : 1040≤b.cost := by unfold cost;omega
  have a := Wheel.move f (k:=18) (by unfold phase cost;omega)
  have p : j-↑b.width+1040+↑(b.cost-1040:Nat)=b.port j := by unfold port;omega
  rw [p] at a
  refine ⟨by rw [←match_count];exact natural a,?_⟩
  have same : ∀i,i<j-↑b.width+1040 → edit x j e i=run x 1040 i := by
    intro i l
    unfold width at l
    rw [edit,Relay.put,if_neg (by omega)]
  have g : ∀i<b.cost-1040, Border (frame (run x 1040) i) (j-↑b.width+1040)
      (b.phase+1040+i) := by
    have w := q.produce v
    rw [show b.cost+34*b.count d=1040+(b.cost-1040+34*b.count d) by omega] at w
    have l := Wheel.move w (k:=b.phase+1040) rfl
    exact fun i l' => l.1 _ (by omega)
  intro i l
  have p1 := Sentry.stable same (fun m u => f.1 m (by omega)) g (i-↑(b.cost-1040:Nat))
    (by omega)
  rw [frame,frame,Int.sub_add_cancel,←run_add,Nat.add_sub_of_le k] at p1
  exact p1.trans ((pass h v).2.2 i l)

end Rule30.HiddenFollow.Phase.Deadline.Block
