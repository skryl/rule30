import Rule30.HiddenFollowDeadlineTape

/-!
A whole program of unbounded delay tests, each feeding the next
control. The initial state occupies at most 68 sites. With the
default terminal continuation the result activates the stationary
detector on one specific tick, or never activates it.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open HiddenTile
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
open Ruler (frame)

def cap (d : Bool) := if d then State.low.code else 0x688c17d48a74536ed
def load (j : Int) (w : Row) (d : Bool) (u : List Block) : Row :=
  fun i => if i<j then tape j u w i else (cap d).testBit (i-j).toNat

def back (k : Int) : List Block → Int
  | [] => k
  | b::u => back k u+↑b.width-↑b.cost

def start (u : List Block) := back (Dock.port (steps u)) u
def board (d : Bool) (u : List Block) := load (start u) (Dock.terminal (steps u)) d u

theorem clock : ∀t : Fin 34,eff (Relay.play (cap false) t.val)=pair (18+t.val) := by
  decide +kernel

theorem start_ok (u : List Block) : port (start u) u=Dock.port (steps u) := by
  have q (k : Int) (v : List Block) : port (back k v) v=k := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      rw [port,back,show b.port (back k v+↑b.width-↑b.cost)=back k v by
        unfold Block.port;omega,ih]
  exact q _ _

theorem loaded (j : Int) (w : Row) (d : Bool) (u : List Block) :
    Input (load j w d u) j d ∧ ∀i,i<j → load j w d u i=tape j u w i := by
  have h : Strip (load j w d u) j 68 (cap d) := by
    intro i l
    rw [load,if_neg (by omega),show (j+↑i-j).toNat=i by omega]
  refine ⟨?_,fun i l => if_pos l⟩
  cases d
  · intro t l
    exact ⟨_,fun i b => Relay.evolve h t i (by omega),clock ⟨t,l⟩⟩
  exact fun i l => h i (by change i<20 at l;omega)

theorem read {x : Row} {j : Int} {d : Bool} (v : Input x j d) : x j=(!d) := by
  cases d
  · have h : Border (frame x 0) j (18+0) := v 0 (by decide)
    rw [Ruler.origin] at h
    obtain ⟨q,g,a⟩ := h.small
    have z := g 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at z
    exact z.trans ((by decide : ∀q : Fin 4,eff q.val=pair (18+0) → q.val.testBit 0=true) q a)
  have h : State.low.On x j := v
  have z := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z

theorem split (j : Int) (u v : List Block) (w : Row) :
    tape j (u++v) w=tape j u (tape (port j u) v w) := by
  induction u generalizing j with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,tape,tape,port,ih]

theorem cell (j : Int) (w : Row) (d : Bool) (u v : List Block) (b : Block) :
    run (load j w d (u++b::v)) (steps u+1040) (port j u-373)=eval d u := by
  obtain ⟨a,h⟩ := loaded j w d (u++b::v)
  conv at h => intro i l; rhs; rw [split]
  obtain ⟨z,g⟩ := travel h a
  rw [run_add]
  exact (Block.pass (b:=b) (w:=tape (b.port (port j u)) v w) g z).1

theorem end_state (d : Bool) (u : List Block) :
    let x := run (board d u) (steps u)
    x (Dock.port (steps u))=(!eval d u) ∧
    ∀i,i<Dock.port (steps u) → x i=Dock.terminal (steps u) i := by
  obtain ⟨a,h⟩ := loaded (start u) (Dock.terminal (steps u)) d u
  have g := travel h a
  rw [start_ok] at g
  exact ⟨read g.1,g.2⟩

theorem fires (d : Bool) (u : List Block) (s : Nat) :
    detector.fires (run (board d u) s) ↔ s=Dock.date (steps u) ∧ eval d u=true := by
  obtain ⟨a,h⟩ := end_state d u
  rw [Sentry.reached (k:=0) (Nat.zero_le _) h,Nat.sub_zero,a]
  simp

theorem fixed (d : Bool) (u : List Block) :
    let b := Restart.base (Turn.extent (Dock.size (steps u)) 78)
    Restart.Past (board d u) (b-4*↑(steps u)) ∧
    ∀i,start u+68≤i → board d u i=false := by
  let b := Restart.base (Turn.extent (Dock.size (steps u)) 78)
  have p : b≤port (start u) u := by
    rw [start_ok]
    unfold b Restart.base Dock.port Turn.origin Turn.port Buffer.center
    omega
  have q : Restart.Past (Dock.terminal (steps u)) b := Turn.west (Dock.size (steps u)) [Dock.invert]
  constructor
  · intro i l
    change i<b-4*↑(steps u) at l
    rw [board,load,if_pos (by have := port_le (start u) u;omega)]
    exact finite q p _ l
  intro i l
  have e : cap d%2^68=cap d := Nat.mod_eq_of_lt (by cases d <;> decide)
  rw [board,load,if_neg (by omega),←e,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
    Bool.false_and]

end Rule30.HiddenFollow.Phase.Deadline
