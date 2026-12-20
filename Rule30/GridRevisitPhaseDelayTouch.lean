import Rule30.GridRevisitPhaseDelayRead

/-!
The active pulse writes the first operand of every passive pair
it crosses. At the write tick all 187 leading cells have a fixed
relation to the two-tick prepared pair. Exactly three flip, one
of which is the raw input. The proof allows any legal relay seam.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic.Touch
open HiddenFollow
open HiddenFollow.Pair
open HiddenTile
open HiddenTile.Relay (seam block play)
open Ruler (frame)

def written (a b : Bool) := (play (cell a b) 2%2^187) ^^^ (2^181+2^183+2^184)

theorem raw_value : ∀a b,(written a b).testBit 181=(!a) := by decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {t : Nat}

theorem travel {T : Nat → Band} (g : Good b T) (s : Strip x j 234 (pattern false b))
    (q : seam.On x (j+↑(234:Nat))) (i : Nat) (l : i≤204) : (T i).On (frame x i) j := by
  induction i with
  | zero =>
    rw [Ruler.origin]
    obtain ⟨i,l,w⟩ := q
    have u := Pace.join (j:=j+↑(234:Nat)) (l:=234) (by rwa [Int.add_sub_cancel])
      w (bound false b)
    obtain ⟨a,c,d⟩ := g.1 ⟨i,l⟩
    dsimp only at a c d
    rw [Int.add_sub_cancel,←c,←d] at u
    exact ⟨i,a,u⟩
  | succ t ih =>
    obtain ⟨i,z,r⟩ := ih (by omega)
    have v := List.all_eq_true.mp (g.2.1 ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [Band.test,Bool.and_eq_true] at v
    exact Band.sound v.2 r

theorem blank (s : Strip x j 234 (pattern false b)) (q : seam.On x (j+↑(234:Nat))) :
    Strip (frame x 53) j 187 (written false b) := by
  cases b
  · obtain ⟨i,l,g⟩ := travel Pair.Data.good s q 53 (by decide)
    have r : ∀i : Fin (Pair.Data.table 53).count, 187≤(Pair.Data.table 53).width i.val ∧
        (Pair.Data.table 53).value i.val%2^187=written false false := by decide +kernel
    exact g.trim (r ⟨i,l⟩).1 (r ⟨i,l⟩).2
  obtain ⟨i,l,g⟩ := travel Pair.Query.good s q 53 (by decide)
  have r : ∀i : Fin (Pair.Query.table 53).count, 187≤(Pair.Query.table 53).width i.val ∧
      (Pair.Query.table 53).value i.val%2^187=written false true := by decide +kernel
  exact g.trim (r ⟨i,l⟩).1 (r ⟨i,l⟩).2

theorem last78 (s : Strip x j 78 (block false)) (q : seam.On x (j+↑(78:Nat)))
    (t : Nat) (l : t≤68) : (Relay.table false t).On (frame x t) j := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    obtain ⟨i,l,w⟩ := q
    have u := Pace.join (j:=j+↑(78:Nat)) (l:=78)
      (by rwa [Int.add_sub_cancel]) w (ordinary false).1.initial
    obtain ⟨a,c,d⟩ := Relay.align false ⟨i,l⟩
    dsimp only at a c d
    rw [Int.add_sub_cancel,Nat.add_comm 78,←c,←d] at u
    exact ⟨i,a,u⟩
  | succ t ih =>
    obtain ⟨i,z,r⟩ := ih (by omega)
    have v := List.all_eq_true.mp (Relay.verified false ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [Stage.test,Bool.and_eq_true] at v
    exact Stage.sound v.2 r

set_option maxRecDepth 8192 in
theorem set (s : Strip x j 234 (pattern true false)) (q : seam.On x (j+↑(234:Nat))) :
    Strip (frame x 53) j 187 (written true false) := by
  let w := 2^78*block true+block true
  have e : pattern true false=2^156*block false+w := by unfold w;decide +kernel
  have c : Cycle 156 w := by unfold w;decide +kernel
  rw [e] at s
  obtain ⟨a,b⟩ := Pair.split (m:=78) s c.initial
  rw [show j+↑(234:Nat)=j+↑(156:Nat)+↑(78:Nat) by omega] at q
  have h := (ordinary false).2 b q
  have u := c.still a (t:=53) (fun i l => h.1 i (by omega))
  obtain ⟨i,l,g⟩ := last78 b q 53 (by decide)
  have r : ∀i : Fin (Relay.table false 53).count,31≤(Relay.table false 53).width i.val ∧
      (Relay.table false 53).value i.val%2^31=0x28e2118c := by decide +kernel
  have y := g.trim (r ⟨i,l⟩).1 (r ⟨i,l⟩).2
  have v := Pace.join (j:=j+↑(156:Nat)) (l:=156)
    (by rwa [Int.add_sub_cancel]) y (c.parts 53).1
  rw [Int.add_sub_cancel,show 2^156*0x28e2118c+layer 156 w 53=written true false by
    unfold w;decide +kernel] at v
  exact v

theorem rewrite (g : (a && b)=false) (s : Strip x j 390 (cell a b))
    (r : Wave x (j+↑(390:Nat)) t) : Strip (frame x (t+189)) j 187 (written a b) := by
  have z : Pass 156 pad 136 :=
    (ordinary false).both (ordinary false) (by decide +kernel)
  obtain ⟨u,v⟩ := Pair.split (m:=156) (n:=234) (u:=pad) s (bound a b)
  rw [show j+↑(390:Nat)=j+↑(234:Nat)+↑(156:Nat) by omega] at r
  have c := z.relay v r
  have p : Cycle 234 (pattern a b) := by
    cases a <;> cases b <;> first | contradiction | decide +kernel
  have f := p.still u c.1
  rw [p.reduce,c.2.2,layer] at f
  rw [show t+189=t+136+53 by omega,Ruler.add]
  cases a
  · exact blank f c.2.1
  cases b
  · exact set f c.2.1
  contradiction

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic.Touch
