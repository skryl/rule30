import Rule30.WatchHeadCanalPrimeVerified

/-! Write the five physical sites once, keeping all context fixed.
There are nineteen immediate trips. Of the thirteen permitted
deliveries, four send the next request and nine lock forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
open Packet

def edit (b : Int) (w : Five) (x : Row) : Row := fun i =>
  if i=b+4 then w.1 else if i=b+5 then w.2.1 else if i=b+6 then w.2.2.1
  else if i=b+7 then w.2.2.2.1 else if i=b+8 then w.2.2.2.2 else x i

def effect (w : Five) := w.1 && w.2.1 && (w.2.2.1 ^^ w.2.2.2.1)
def instant := [0,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30]

theorem now : verify hot 7 4 (instant.map packWord)=true := by decide +kernel

theorem classes (w : Five) :
    (if accepts w then
      if effect w then number w∈later else number w∈fast ∨ number w∈slow
     else number w∈instant) := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

variable {b : Int} {x : Row}

theorem initial (w : Five) (h : contact x b) : Lower (edit b w x) b 4 := by
  intro i
  simp only [edit,if_neg (by omega : b-↑i≠b+4),if_neg (by omega : b-↑i≠b+5),
    if_neg (by omega : b-↑i≠b+6),if_neg (by omega : b-↑i≠b+7),
    if_neg (by omega : b-↑i≠b+8)]
  exact h.1 i

theorem literal (w : Five) (x : Row) (b : Int) : packet b (edit b w x)=w := by
  simp [packet,edit]

theorem unchanged (h : packet b x=prime) : edit b prime x=x := by
  rw [←h]
  funext i
  simp only [edit,packet]
  repeat
    first | rfl | (subst i;rfl) | split

private def update (w : Five) (i : Nat) :=
  if i=3 then w.1 else if i=4 then w.2.1 else if i=5 then w.2.2.1
  else if i=6 then w.2.2.2.1 else if i=7 then w.2.2.2.2 else (0x30db:Nat).testBit i

private theorem bits (w : Five) :
    ∀i : Fin 16,(packWord (number w)).testBit i.val=update w i.val := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

theorem patch (w : Five) (h : contact x b) :
    Has (edit b w x) (b+1) 16 (packWord (number w)) := by
  intro i l
  rw [show (packWord (number w)).testBit i=update w i from bits w ⟨i,l⟩,
    update,h.2 _ l,edit]
  simp only [
    show b+1+↑i=b+4 ↔ i=3 by omega,show b+1+↑i=b+5 ↔ i=4 by omega,
    show b+1+↑i=b+6 ↔ i=5 by omega,show b+1+↑i=b+7 ↔ i=6 by omega,
    show b+1+↑i=b+8 ↔ i=7 by omega]

theorem response (w : Five) (h : contact x b) :
    let y := edit b w x
    if accepts w then (if effect w then First y b 20 else Off y b)
    else First y b 7 := by
  have e := classes w
  have a := initial w h
  have u := patch w h
  dsimp only
  split
  · rename_i g
    rw [if_pos g] at e
    split
    · rename_i f
      rw [if_pos f] at e
      exact alarm a u (List.mem_map_of_mem e) trip
    rename_i f
    rw [if_neg f] at e
    rcases e with l|l
    · exact quiet a u (List.mem_map_of_mem l) short
    exact quiet a u (List.mem_map_of_mem l) long
  rename_i g
  rw [if_neg g] at e
  exact alarm a u (List.mem_map_of_mem e) now

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
