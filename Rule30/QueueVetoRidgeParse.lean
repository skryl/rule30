import Rule30.QueueVetoRidgeAlarm

/-! Recover the program. A terminator at the next even code index
makes this a finite raw description for every finite payload. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def parse (s : Nat → Bool) : Nat → Option Word
  | 0 => none
  | n+1 => if s 0 then (parse (fun k => s (k+4)) n).map (List.cons (s 2)) else some []

theorem decode (s : Nat → Bool) (w : Word) (n : Nat) (l : w.length<n)
    (g : ∀j v,(code w)[j]?=some v → s (2*j)=v) : parse s n=some w := by
  induction w generalizing s n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => rw [parse,show s 0=false from g 0 false rfl];rfl
  | cons b w ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [parse,show s 0=true from g 0 true rfl,show s 2=b from g 1 b rfl,if_pos rfl]
      have p (j : Nat) (v : Bool) (h : (code w)[j]?=some v) : s (2*j+4)=v := by
        rw [show 2*j+4=2*(j+2) by omega]
        apply g
        rw [code,List.getElem?_cons_succ,List.getElem?_cons_succ,h]
      rw [ih _ _ (by rw [List.length_cons] at l;omega) p]
      rfl

theorem parsed (a b : Bool) (w : Word) (n : Nat) (l : w.length<n) :
    parse (install a b w).atIndex n=some w := by
  apply decode _ _ _ l
  intro j v h
  simpa only [Nat.zero_add] using maskAt a b (d:=0) h (by decide)

theorem masksEqual {a b c d : Bool} {u : Board a b} {v : Board c d}
    (h : u.raw=v.raw) : u.atIndex=v.atIndex := by
  funext j
  have e := u.edge (900+j)
  rw [h] at e
  rw [Board.atIndex,Board.atIndex,h,e.unique (v.edge _)]

theorem pins (a b : Bool) (w : Word) : row a b w 35=a ∧ row a b w 34=b := by
  rw [row,Board.upper _ _ (by decide),Board.upper _ _ (by decide)]
  exact Race.pins a b

theorem injective {a b c d : Bool} {w z : Word} (h : row a b w=row c d z) :
    a=c ∧ b=d ∧ w=z := by
  obtain ⟨e,f⟩ := pins a b w
  rw [h,(pins c d z).1] at e
  rw [h,(pins c d z).2] at f
  have u := parsed a b w (w.length+z.length+1) (by omega)
  rw [masksEqual (u:=install a b w) (v:=install c d z) h,parsed _ _ _ _ (by omega)] at u
  exact ⟨e.symm,f.symm,(Option.some.inj u).symm⟩

end Rule30.QueueVeto.Ridge
