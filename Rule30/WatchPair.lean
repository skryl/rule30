import Rule30.WatchRespond

/-!
Two literal input cells start a four-phase word. Four crossings
produce the complement of the first input and equality of the two
inputs. These are the two operands of subsequent additions.
-/
namespace Rule30.Watched.Control.Twelve.Quarter.Pair

open Store
open Gates (Op result)

def load (a b : Bool) := 0x1e71d966af4341d5 ||| (a.toNat <<< 1) ||| (b.toNat <<< 18)
def Has (x : Nat) (a b : Bool) := x%2^117=load a b

private theorem table : ∀ a b : Bool,
    let x := load a b
    x<2^117 ∧ x.testBit 0=true ∧ x.testBit 1=a ∧ x.testBit 18=b ∧
      after x 4%2^45=pattern (!a) (a==b) := by decide +kernel

theorem encode (a b : Bool) (extra : Nat) :
    Has (load a b+2^117*extra) a b := by
  have e := (table a b).1
  unfold Has
  omega

variable {x : Nat} {a b : Bool}

theorem odd (h : Has x a b) : x.testBit 0=true :=
  (Match.same (n:=117) h _ (by decide)).trans (table a b).2.1

theorem input (h : Has x a b) (g : Op) (d r : Nat) (cs : List Nat) :
    let s := start g (d+4) (r+4) x cs
    s (50+↑(12*d))=a ∧ s (67+↑(12*d))=b := by
  have m := Match.same (n:=117) h
  obtain ⟨_,_,u,v,_⟩ := table a b
  dsimp only
  rw [show (50:Int)+↑(12*d)=1+↑(12*(d+4)+1) by omega,
    show (67:Int)+↑(12*d)=1+↑(12*(d+4)+18) by omega,sites,sites]
  exact ⟨(m _ (by decide)).trans u,(m _ (by decide)).trans v⟩

theorem acquired (h : Has x a b) : Word (after x 4) (!a) (a==b) := by
  have m := Match.same (n:=117) h
  have e := Cargo.move_match (n:=45) (Cargo.move_match (Cargo.move_match (Cargo.move_match m)))
  exact e.clip.trans (table a b).2.2.2.2

theorem handoff (h : Has x a b) (g : Op) (d r : Nat) (cs : List Nat) :
    Gap (start g (d+4) (r+4) x cs) 120 (start g d r (after x 4) cs) := by
  have t := paired (odd h) g 4 d r cs
  rw [Nat.add_comm 4 r] at t
  exact t

theorem schedule (h : Has x a b) (g : Op) (d r : Nat) (ops : List Instruction) :
    let s := full g (d+4) (r+4) x ops
    let q := result g (first (!a) d) (second (!a) (a==b) d)
    if d<r then First s (30*d+120)
    else if r<d then First s (30*r+121)
    else match verdict ops q with
      | none => ¬alarm.eventually s
      | some i => First s (30*d+184+(100*i+1)) := by
  have k := handoff h g d r (train ops probe)
  have e := Quarter.schedule (acquired h) g d r ops
  dsimp only at e ⊢
  split
  · rw [if_pos ‹d<r›] at e
    rw [Nat.add_comm (30*d) 120]
    exact k.completes e
  rw [if_neg ‹¬d<r›] at e
  split
  · rw [if_pos ‹r<d›] at e
    rw [show 30*r+121=120+(30*r+1) by omega]
    exact k.completes e
  rw [if_neg ‹¬r<d›] at e
  cases v : verdict ops (result g (first (!a) d) (second (!a) (a==b) d)) <;> rw [v] at e
  · exact mt k.eventual.mp e
  rename_i i
  dsimp only at e ⊢
  rw [show 30*d+184+(100*i+1)=120+(30*d+64+(100*i+1)) by omega]
  exact k.completes e

end Rule30.Watched.Control.Twelve.Quarter.Pair
