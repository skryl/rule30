import Rule30.QuickLibraryBraid

/-!
The crossing takes 192 ticks. Forgetting two sites at the marked
ticks keeps the number of candidate prefixes small. No restrictions
are placed on either exterior, even alongside the moving reader.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet Plan.Packed

private def schedule := 0xf03cf3e1c303c00cf87e7c3c0f870c270033e1e70c270000

private def input (a : Bool) (d : Record) := join 1 274 (frame d 11) (tag a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checks (a : Bool) (d : Record) :
    Trace.accepts (fun t => edge (11+t)) (tag (select a d)) 10 schedule 0 284
      [input a d] 192=true := by
  rcases d with ⟨l,r⟩
  cases a <;> cases l <;> cases r <;> decide +kernel

variable {x : Row} {j : Int} {a : Bool} {d : Record}

theorem crossing (data : Has x (j-274) 274 (frame d 11))
    (address : Has x j 10 (tag a)) :
    Has (run x 192) (j-82) 10 (tag (select a d)) ∧
      ∀ t<192, Has (run x t) (j-274+↑t) 2 (edge (11+t)) := by
  have h : Has x (j-274) 284 (input a d) := data.append
    (by rw [show j-274+↑(274:Nat)=j by omega];exact address)
  have ready : Trace.window x (j-274) 284 ∈ [input a d] := by
    rw [Trace.crop h (Nat.le_refl _),List.mem_singleton]
    rcases d with ⟨l,r⟩
    cases a <;> cases l <;> cases r <;> decide +kernel
  have u := Trace.sound ready (checks a d)
  rw [show j-274+↑(192:Nat)=j-82 by omega] at u
  simpa only [Nat.zero_add] using u

theorem address_bit (h : Has x j 10 (tag a)) : x (j+7)=(!a) := by
  have e := h 7 (by decide)
  rw [tag_bits,if_pos rfl] at e
  exact e.symm

theorem display (h : Has x j 10 (tag a)) : step x (j+1+7)=a := by
  have u := ((h.after 1 (m:=8) (by decide)) 7 (by decide)).symm
  exact u.trans (by cases a <;> decide +kernel)

theorem raw (data : Has x (j-274) 274 (frame d 11)) :
    step x (j+1-79)=d.1 ∧ step x (j+1-11)=d.2 := by
  have u := data.after 1 (m:=272) (by decide)
  change run x 1 (j+1-79)=d.1 ∧ run x 1 (j+1-11)=d.2
  rw [show j+1-79=j-274+↑(1:Nat)+↑(195:Nat) by omega,
    show j+1-11=j-274+↑(1:Nat)+↑(263:Nat) by omega,←u 195 (by decide),←u 263 (by decide)]
  rcases d with ⟨l,r⟩
  cases l <;> cases r <;> decide +kernel

end Rule30.Quick.Seven.Library.Braid
