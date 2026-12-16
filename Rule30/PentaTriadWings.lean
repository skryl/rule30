import Rule30.PentaTriadReturn

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

def owner (p : Program Q) (i : Q) (z r : Bool) := current (dest i z (p i)) r

theorem side (p : Program Q) (i : Q) (z q r b : Bool) (m : Nat) :
    Relay p z q q (wing (pending i r) b m) (wing (owner p i z r) b m) := by
  unfold wing Counter.run
  induction numeral b m with
  | nil => exact Relay.nil _ _ _
  | cons a w ih => exact (push p i z q r (.value b a)).chain ih

theorem retain (p : Program Q) (i : Q) (z q r : Bool) (m : Nat) :
    Relay p z q q (Counter.block (pending i r) m)
      (Counter.block (owner p i z r) m) := by
  have h : Relay p z q q (middle (pending i r)) (middle (owner p i z r)) :=
    (push p i z q r .left).chain ((push p i z q r .mid).chain (push p i z q r .right))
  exact ((side p i z q r false m).chain h).chain (side p i z q r true m)

def tested (i : Q) (r : Bool) (m : Nat) :=
  changed i r false m ++ [answer i (Counter.zero m)] ++ changed i r true m


theorem relayTest (e : target (p i)=r) (m : Nat) :
    Relay p (Counter.zero m) false (Counter.zero m) (tested i r m)
      (Counter.block (owner p i (Counter.zero m) r) (m-1)) := by
  have f := report p i (Counter.zero m)
  rw [e] at f
  exact ((side p i _ false r false _).chain f).chain (side p i _ _ r true _)

theorem checkTest (h : Testing p i r) (e : p i≠.halt) (m : Nat) :
    Pass p false (encoded (Counter.block (current i r) m)) false (encoded (tested i r m)) := by
  have a := live e r m
  rw [split] at a
  have u := lift (h.front m) (fun b g => a b (List.mem_append_left _ g))
  have v := lift (h.back m) (fun b g => a b (List.mem_append_right _ g))
  rw [split]
  simpa only [encoded,tested,List.map_append] using u.thenDo v

theorem bypass (w : Bool) (e : ∀c,rule p (current i r c)=keep (pending i r c) w)
    (f : p i≠.halt) (n : Nat) :
    Pass p false (encoded (Counter.block (current i r) n))
      false (encoded (Counter.block (pending i r) n)) :=
  lift (keepBlock e false n) (live f r n)


end Rule30.Penta.Triad
