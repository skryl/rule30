import Rule30.Quad.GliderFetchEdit

/-! After the diagnostic the whole remaining record sequence is still
usable. Its visits shift by 46 ordinary ticks and 46 ordinary sites. -/
namespace Rule30.Quad.Glider.Fetch
open Ruler
open Branch (Block)
open Tally (program deck elapsed tail Machine)
open Lamp.Block (total)

theorem elapsedAdd (p : Tally.Program) (i k : Nat) :
    elapsed p (i+k)=elapsed p i+elapsed (tail p i) k := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih => rw [Nat.add_succ,elapsed,ih,elapsed,tail,Nat.add_assoc]

theorem resume {w : Block} {i t k u : Nat} {r : Record} {v : Int}
    (z : Kicked w i t) (a : startRay w i+↑t= -78)
    (h : Position w (i+1+k) r) (e : 2875+elapsed (tail (program w) (i+1)) k=u)
    (b : startRay w (i+1+k)+↑(t+1035:Nat)+↑u=v-78) :
    Display (restore (Threshold.seed w) t) u v r := by
  have g := (z.ready.run k).ready
  rw [←add,e,Tally.tail_add,show startRay w (i+1)-5048*↑k=startRay w (i+1+k) by
    unfold startRay;omega] at g
  apply inspect (↑(t+1035:Nat)) g (by rw [Tally.tail,Nat.add_zero,h.head]) h.next b
  intro d j lo
  rw [←add]
  apply editColumns a
  have room := h.room
  have endAt := Threshold.endSlot w.length
  unfold startRay at lo
  omega

def modified (w : Block) (m : Memory) (d : Nat) :=
  restore (input w m) (arrival w.length d)

private theorem atSelected (w : Block) (m : Memory) (d : Nat) (a : total w= -(d:Int)) :
    Tally.elapsed (program (code w m)) (slot w.length d)=arrival w.length d ∧
    startRay (code w m) (slot w.length d)+↑(arrival w.length d)= -78 := by
  obtain ⟨u,v⟩ := schedule w m d d a (Nat.le_refl _)
  unfold startRay
  rw [(totals w m).1]
  simpa [offset,delay,address] using And.intro u v

theorem redirect (w : Block) (m : Memory) (d : Nat) (a : total w= -(d:Int))
    (ha : (m d).a=false) (hb : (m d).b=true) :
    run (input w m) (arrival w.length d+1035) (-423)=false ∧
    Redirect (modified w m d) (m d) := by
  have b := Threshold.lowerBound w
  have g := (located w m d (by omega)).1
  have q := (selected w m d a).2.invert
  obtain ⟨p,h⟩ := atSelected w m d a
  exact ⟨by simpa [hb] using q,effect g h (kick g ha hb p)⟩

theorem subsequent (w : Block) (m : Memory) (d e : Nat) (a : total w= -(d:Int)) (lt : e<d)
    (ha : (m d).a=false) (hb : (m d).b=true) :
    Display (modified w m d) (177744*(d-e)-989) (offset d e+46) (m e) := by
  have b := Threshold.lowerBound w
  let i := slot w.length d
  let j := slot w.length e
  let k := j-(i+1)
  have fit : i+1+k=j := by unfold k i j slot width;omega
  have g := (located w m d (by omega)).1
  have v := (located w m e (by omega)).1
  obtain ⟨p,h⟩ := atSelected w m d a
  obtain ⟨q,r⟩ := schedule w m d e a (by omega)
  apply resume (k:=k) (kick g ha hb p) h
  · rw [fit];exact v
  · have z := elapsedAdd (program (code w m)) (i+1) k
    rw [fit,elapsed,show i=slot w.length d by rfl,
      p,g.head,ha,hb,show (Tally.Op.sense false true).ticks=3864 by decide] at z
    unfold i j at *
    unfold delay at q
    omega
  rw [fit,startRay,(totals w m).1]
  unfold address delay at r
  unfold j
  omega

end Rule30.Quad.Glider.Fetch
