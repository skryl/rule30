import Rule30.ForwardLoomSpindleNandWire
import Rule30.ForwardLoomRetryReceipt

/-! Recover both initial records and their actual daughters at
separate sites. The remaining queue can then be decoded on every
later visit. The empty state itself presents 0110. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open HiddenTile.Holly (Phase data width)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (stride source)
open Bobbin.Logic (bit pair)

variable {x : Row} {a b : Bool} {k : Nat}

theorem output {f : Feed} {s : Slots} {n : Nat} (g : Aligned x f n (code s)) :
    read x=s := by
  obtain ⟨l,h,b,c⟩ := projections s
  have e (j : Nat) (q : j<8) : x ↑j=(data (code s)).testBit j := by
    simpa using (g.word j (by omega)).symm
  unfold read
  rw [show x 4=_ from e 4 (by decide),show x 6=_ from e 6 (by decide),
      show x 7=_ from e 7 (by decide),h,b,c]

theorem Loaded.records (g : Loaded x a b) :
    read x=⟨a,b,true⟩ ∧ read (run x stride)=⟨b,!a,true⟩ ∧
    read (run x (stride*2))=⟨!a,!b,true⟩ := by
  have v := g.after 2
  rw [value,path,(started _ _).1] at v
  exact ⟨output (s:=pending a b) g,output (s:=pending b (!a)) (g.after 1),output v⟩

theorem Loaded.words (g : Loaded x a b) :
    line source (pair a b) 5=
      bit (run x stride 4) ++ [false] ++ bit (run x stride 6) ∧
    line source (pair a b) 10=
      [false] ++ bit (run x (stride*2) 4) ++ bit (run x (stride*2) 6) := by
  have h (y : Row) : y 4=(read y).a ∧ y 6=(read y).b := ⟨rfl,rfl⟩
  rw [(h (run x stride)).1,(h (run x stride)).2,(h (run x (stride*2))).1,
      (h (run x (stride*2))).2,g.records.2.1,g.records.2.2]
  exact staged _ _

theorem Loaded.rest (g : Loaded x a b) (k : Nat) (r : Rest) :
    shows (run x (stride*(k+2))) (encode r) ↔ r=path a b k := by
  rw [observed (g.after _),value,decode]

theorem Loaded.tape (g : Loaded x a b) (r : Rest)
    (q : shows (run x (stride*(k+2))) (encode r)) :
    line source (pair a b) (5*(k+2))=Nand.tape r := by
  rw [(g.rest _ _).mp q,queue]

theorem marked {i : Phase} (g : Aligned x control k i) : Retry.packet x ↔ i=4 := by
  have h (r : Nat) (l : r≤7) : x ↑r=(data i).testBit r := by
    have w : 8≤width i := (show ∀q,8≤width q by decide) _
    simpa using (g.word r (by omega)).symm
  unfold Retry.packet
  rw [show x 4=_ from h 4 (by decide),show x 5=_ from h 5 (by decide),
    show x 6=_ from h 6 (by decide),show x 7=_ from h 7 (by decide)]
  exact (show ∀i : Phase,((data i).testBit 4=false ∧ (data i).testBit 5=true ∧
    (data i).testBit 6=true ∧ (data i).testBit 7=false) ↔ i=4 by decide) _

theorem Loaded.signal (g : Loaded x a b) (k : Nat) :
    Retry.packet (run x (stride*k)) ↔ line source (pair a b) (5*k)=[] := by
  rw [marked (g.after _),vacant]

end Rule30.ForwardLoom.Spindle.Nand
