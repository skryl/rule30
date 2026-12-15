import Rule30.HiddenTileHollyBridgePort

/-! The raw source head on every turn. The three sites of the
crossing carry the current older digit and the two append choices. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word)
open Queue (input tape)

def At (x : Row) (a b : Bool) (ds : Word) (k : Nat) :=
  ∃y,Packet (orbit x k) (turn (feed ds k) y) (reg a b ds k)
def read (x : Row) (ds : Word) (k : Nat) : Bool :=
  if k<2 then orbit x k 6
  else if k<drain ds then
    if k%3=2 then run (orbit x k) 64389 2380 else orbit x k 2
  else !(orbit x k 4)

variable {x : Row} {a b : Bool} {ds : Word} {j k : Nat}

theorem At.window (g : At x a b ds (date j)) (h : j<ds.length) :
    run x (period*date j+64389) 2380=digit ds j ∧
    run x (period*date j+64389) 2382=b ∧ run x (period*date j+64389) 2383=a := by
  obtain ⟨y,q⟩ := g
  rw [(high h).1,stored a b h] at q
  rw [run_add]
  exact Bridge.window (y:=y) q

theorem At.first (g : At x a b ds 0) : orbit x 0 6=a := by
  obtain ⟨_,q⟩ := g
  exact q.cells.2.1.trans ((by decide : ∀a b : Bool,(boot a b).val.testBit 1=a) _ _)

theorem At.second (g : At x a b ds 1) :
    orbit x 1 6=b ∧ orbit x 1 7=a := by
  obtain ⟨_,q⟩ := g
  rw [firstPair] at q
  have h := q.cells
  have u := (by decide : ∀a b : Bool,(reverse a b).val.testBit 1=b ∧
    (reverse a b).val.testBit 0=a) a b
  exact ⟨h.2.1.trans u.1,h.2.2.trans u.2⟩

theorem At.released (g : At x a b ds (drain ds+k)) :
    let t := source a b ds (drain ds+k)
    orbit x (drain ds+k) 4=(!(t.head?.getD false)) ∧
    orbit x (drain ds+k) 6=t[1]?.getD false ∧ orbit x (drain ds+k) 7=t[2]?.getD false := by
  obtain ⟨_,q⟩ := g
  rw [outputAt] at q
  have h := q.cells
  rw [after]
  have v : Queue.fits (tape (output a b k)) := by rw [Queue.fits,Queue.tape.round]
  have u := v.bits
  rw [Queue.tape.round] at u
  exact ⟨h.1.trans u.1,h.2.1.trans u.2.1,h.2.2.trans u.2.2⟩

theorem At.head (g : At x a b ds k) :
    read x ds k=(source a b ds k).head?.getD false := by
  rw [read]
  split
  · rename_i l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact g.first
    rw [Bridge.first]
    exact g.second.1
  rename_i l
  split
  · rename_i u
    let j := (k-2)/3
    have h : j<ds.length := by unfold j;unfold drain date at u;omega
    have q := waiting (List.drop_eq_getElem_cons h) (phase a b (Nat.le_of_lt h))
    rcases (show k=date j ∨ k=date j+1 ∨ k=date j+2 by unfold date j;omega) with r|r|r
    · rw [r] at g ⊢
      rw [if_pos (by unfold date;omega),q.1,orbit,←run_add,(g.window h).1,digit,
        List.getElem?_eq_getElem h]
      rfl
    · rw [r] at g ⊢
      rw [if_neg (by unfold date;omega),q.2.1]
      exact zero g.choose_spec
    rw [r] at g ⊢
    rw [if_neg (by unfold date;omega),q.2.2.1]
    exact zero g.choose_spec
  rename_i h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show drain ds≤k by omega)
  rw [g.released.1,Bool.not_not]

theorem At.action (g : At x a b ds k) (h : source a b ds k=d::qs) :
    source a b ds (k+1)=if read x ds k then qs++Ivy.Fifo.table program k else qs := by
  rw [g.head,source,Ivy.Fifo.tick,←source,h]
  rfl

theorem At.delayed (g : At x a b ds 0) (h : At x a b ds 1) (r : At x a b ds (drain ds)) :
    Queue.tape (codeValue [orbit x (drain ds) 4,orbit x (drain ds) 6,orbit x (drain ds) 7])=
      issued (orbit x 0 6) (orbit x 1 6) := by
  obtain ⟨_,q⟩ := r
  have u := q.cells
  rw [u.1,u.2.1,u.2.2,reads,g.first,h.second.1,←release a b ds]
  rw [←Nat.add_zero (drain ds),outputAt,after]

end Rule30.HiddenTile.Holly.Home.Bridge
