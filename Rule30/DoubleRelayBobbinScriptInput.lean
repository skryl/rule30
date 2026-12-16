import Rule30.DoubleRelayBobbinScriptCost

/-! In the initial seek pass only Z registers are flagged. The exact
initial size follows from counting those flags in both banks. -/
namespace Rule30.DoubleRelay.Bobbin.Script
set_option Elab.async false

private theorem lead (x : Deck.Cell PC) (w : List (Deck.Cell PC)) (b : Bool) :
    Track.mark b (x::w)=.cell b x::Track.mark false w := by cases w <;> rfl

private theorem margins (w : List (Deck.Cell PC)) (b : Bool)
    (k : ∀x∈w,machine.kind x=.prefix) :
    ((Track.mark b w).map (Track.width machine alphabet.B)).sum =
      w.length*65536 + Track.count machine w*16384 := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [lead,List.map_cons,List.sum_cons,ih false (fun y h => k y (.tail _ h)),
      Track.width,k x (.head _),base,List.length_cons,Track.count,Track.count,List.filter_cons]
    cases a : machine.flag x <;> simp <;> omega

variable {m : Nat} (p : Table m) (s : State m)

theorem flagged :
    Track.count machine (cells p s)=2*2^s.pc.val := by
  rw [cells,Deck.input,machine,Deck.flags]
  have u (side : Bool) :
      Deck.marks (Deck.select (program (initial p s).pc)) (Deck.bank side (initial p s)) =
        2^s.pc.val := (Deck.fit side (initial p s)).counts .Z
  rw [u,u,Nat.two_mul]

private theorem lastSum (u : List Nat) (v : Nat) : (u++[v]).sum=u.sum+v := by
  induction u with
  | nil => simp
  | cons x u ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem inputExact :
    (input p s).length =
      8*((2*(2^s.x+2^s.y+2^s.pc.val+(tape p).length)+2)*12885164032 +
         8192+2^s.pc.val*32768) := by
  have k (x : Deck.Cell PC) (h : x∈cells p s) : machine.kind x=.prefix := by
    simp only [cells,Deck.input,Deck.load,List.mem_append,List.mem_map,List.mem_cons] at h
    rcases h with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩ <;> rfl
  have u : alphabet.size machine = 12885098496 := by
    rw [←Track.Alphabet.program_length]
    exact payloadExact
  rw [input,Weave.length,word,Track.Alphabet.input_length,List.map_append,
    List.map_singleton,lastSum,margins _ _ k,
    Track.width,flagged,width,base,u]
  omega

end Rule30.DoubleRelay.Bobbin.Script
