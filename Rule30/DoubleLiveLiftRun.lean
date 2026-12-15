import Rule30.DoubleLiveLiftWalk

/-!
A single infinite path with both tests and a same-time causal
intervention available on every round. The physical mass bits
at each successive boost form an increasingly long prefix of ones.
-/
namespace Rule30.Two.Lift
open Ruler (frame)
open Ladder (install)
open LiveCycle (delay)

structure Node (r : Nat → Int) (x : Row) where
  time : Nat
  tap : Nat
  count : Nat
  ready : Idle r (frame x time) tap count
  odd : count%2=1

variable {r : Nat → Int} {x : Row} {i j : Nat}

def Round (a b : Node r x) :=
  b.count=a.count+2 ∧ a.tap<b.tap ∧
    ∃ k u v, b.tap=level b.count k ∧
      Walk r x a.time a.tap u b.tap (2*b.count+2) ∧
      read r b.tap (frame x u)=⟨.drain,0,b.count⟩ ∧
      flag (frame x u) b.count (r b.tap)=true ∧ Fork r x u k b.count ∧
      Walk r x u b.tap v b.tap (2*b.count+1) ∧
      read r b.tap (frame x v)=⟨.back true,b.count,0⟩ ∧
      flag (frame x v) b.count (r b.tap)=true ∧
      Walk r x v b.tap b.time b.tap 1

theorem Round.walk {a b : Node r x} (h : Round a b) :
    Walk r x a.time a.tap b.time b.tap (4*b.count+4) := by
  obtain ⟨_,_,_,_,_,_,p,_,_,_,q,_,_,g⟩ := h
  rw [show 4*b.count+4=2*b.count+2+(2*b.count+1)+1 by omega]
  exact (p.chain q).chain g

theorem Node.boost (a : Node r x) : read r a.tap (frame x a.time)=⟨.boost,a.count,0⟩ := by
  rw [a.ready.readback];simp [idle,Ladder.odd,a.odd]

theorem Round.later {a b : Node r x} (h : Round a b) : a.time<b.time := by
  have z := (h.walk.law (.idle a.ready)).1
  omega

theorem Node.follow (a : Node r (install i j)) : ∃ b, Round a b := by
  obtain ⟨y,p,h⟩ := a.ready.prepare a.odd
  obtain ⟨k,t,z,q,f,g,l⟩ := h.load (by have := a.odd;omega)
  obtain ⟨u,b,rw1,c⟩ := f.sweep
  obtain ⟨rw2,d⟩ := c.returning
  obtain ⟨v,_,rw3,e⟩ := d.sweep
  obtain ⟨w,rw4,m⟩ := e.open
  let next : Node r (install i j) := ⟨w,level (a.count+2) k,a.count+2,m,e.odd⟩
  have branch := c.fork (by unfold written;omega) (by unfold written;omega)
  refine ⟨next,rfl,z,k,u,v,rfl,?_,?_,?_,branch,?_,?_,?_,rw4⟩
  · change Walk r _ _ _ _ _ (2*(a.count+2)+2)
    rw [Nat.add_comm];exact (p.chain q).chain rw1
  · exact c.readback.trans (Ladder.empty_X _)
  · exact c.raw.zero.1
  · change Walk r _ _ _ _ _ (2*(a.count+2)+1)
    rw [Nat.add_comm];exact rw2.chain rw3
  · exact e.readback.trans (Ladder.empty_Y e.odd)
  exact e.raw.zero.1

theorem Node.path (a : Node r (install i j)) :
    ∃ f : Nat → Node r (install i j), f 0=a ∧ ∀ u, Round (f u) (f (u+1)) := by
  let g (b : Node r (install i j)) := Classical.choose b.follow
  let f (u : Nat) : Node r (install i j) := Nat.rec a (fun _ b => g b) u
  exact ⟨f,rfl,fun u => Classical.choose_spec (f u).follow⟩

theorem unbounded (i j : Nat) (b : (i+j)%2=1) :
    ∃ r, ∃ f : Nat → Node r (install i j),
      delay i j<(f 0).time ∧ (f 0).time≤delay i j+310*stride (i+j) ∧
      ∀ a : Nat,
        (f a).count=i+j+2*a ∧
        read r (f a).tap (frame (install i j) (f a).time)=⟨.boost,i+j+2*a,0⟩ ∧
        (∀ u<i+j+2*a, frame (install i j) (f a).time (r u)=true) ∧
        frame (install i j) (f a).time (r (i+j+2*a))=false ∧
        Round (f a) (f (a+1)) := by
  obtain ⟨r,g⟩ := (Ladder.tail i j).launch (delay i j)
  rw [←Ladder.encoded] at g
  obtain ⟨t,p,l,h,_⟩ := arm g _ b
  rw [←after] at h
  let start : Node r (install i j) := ⟨_,_,_,h,b⟩
  obtain ⟨f,m,q⟩ := start.path
  have count (a : Nat) : (f a).count=i+j+2*a := by
    induction a with
    | zero => rw [m];rfl
    | succ a ih => rw [(q a).1,ih];omega
  refine ⟨r,f,by rw [m];unfold start;dsimp;omega,by rw [m];unfold start;dsimp;omega,fun a => ?_⟩
  have z := (f a).ready.data
  refine ⟨count a,by rw [(f a).boost,count],?_,?_,q a⟩
  · rw [←count];exact z.prefix_ones
  rw [←count];exact z.stop

end Rule30.Two.Lift
