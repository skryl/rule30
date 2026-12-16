import Rule30.PentaDifferenceAlarm

/-! At fixed site −7 the reference column is a 442-tick heartbeat.
It stays exact through the last tick before arrival. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

set_option maxHeartbeats 5000000 in
theorem onBeat : ∀ u : Fin 68, ∀ k : Fin 8, 10*k.val+u.val≤73 →
    let r := 73-10*k.val-u.val
    (table middle u.val).low.testBit r=lane false u.val (↑r-78) := by decide +kernel

theorem untouched {x : Row} {j : Int} {m t : Nat}
    (h : Hot x j (track m)) (l : t<68*m) :
    Ruler.frame x t (j-10*↑m+5-↑t)=lane false t (-10*↑m+5-↑t) := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [track,Balance.blanks,List.replicate_succ,List.cons_append] at h
    by_cases a : t<68
    · obtain ⟨g,w⟩ := h.strip t (by change t≤68;omega)
      have c : Cold (Ruler.frame x t) (j-78) t (track m) := by
        change Cold _ (j-78) (0+t) _ at g
        rw [Nat.zero_add] at g;exact g
      by_cases u : 73<10*m+t
      · rw [under c (by omega) (by omega),lane,lane,
          show (j-10*↑(m+1)+5-↑t-(j-78))%26=(-10*↑(m+1)+5-↑t)%26 by omega]
      let r := 73-10*m-t
      have f := Balance.common a w r (by unfold r;omega)
      have e := onBeat ⟨t,a⟩ ⟨m,by omega⟩ (by dsimp;omega)
      change (table middle t).low.testBit r=lane false t (↑r-78) at e
      rw [e,show j-↑(span middle)+↑r=j-10*↑(m+1)+5-↑t by
        change j-78+↑r=_;unfold r;omega,
        show (↑r:Int)-78= -10*↑(m+1)+5-↑t by unfold r;omega] at f
      exact f
    have g : Hot (Ruler.frame x 68) (j-78) (track m) := h.next
    have f := ih (t:=t-68) g (by omega)
    rw [←Ruler.add,show 68+(t-68)=t by omega,
      show j-78-10*↑m+5-↑(t-68)=j-10*↑(m+1)+5-↑t by omega,
      lane,clock,show (t-68)%17=t%17 by omega,
      show (-10*↑m+5-↑(t-68):Int)%26=(-10*↑(m+1)+5-↑t)%26 by omega] at f
    exact f

def beat (t : Nat) := reading (-7) t

theorem modBeat (t : Nat) : beat t=beat (t%442) := by
  unfold beat reading lane clock
  rw [show t%442%17=t%17 by omega,
    show (-7-↑(t%442)-90:Int)%26=(-7-↑t-90)%26 by omega]

theorem periodic (t : Nat) : beat (t+442)=beat t := by
  rw [modBeat,modBeat t,show (t+442)%442=t%442 by omega]

variable {s : Stream} {i t : Nat}

theorem First.same (e : First s i) (a : t<arrival i) : run (row s) t (-7)=beat t := by
  by_cases g : t<delay i
  · have u := under (e.early g (t+1)) (i:=-7-↑t) (by omega) (by omega)
    rwa [Ruler.frame,Int.sub_add_cancel] at u
  have d := schedule i
  have h := untouched (t:=t-delay i) (e.travel (turns i)) (by omega)
  rw [←Ruler.add,show delay i+(t-delay i)=t by omega,
    Ruler.frame,show (90:Int)-10*↑(turns i)+5-↑(t-delay i)+↑t= -7 by omega,
    lane,clock,show (t-delay i)%17=t%17 by omega,
    show (-10*↑(turns i)+5-↑(t-delay i):Int)= -7-↑t-90 by omega] at h
  exact h

theorem First.broken (e : First s i) :
    run (row s) (arrival i) (-7)=false ∧ beat (arrival i)=true := by
  have f := e.entry.word 5 (by decide)
  rw [Ruler.frame,show (-12:Int)-↑(arrival i)+↑(5:Nat)+↑(arrival i)= -7 by omega] at f
  rw [modBeat,(schedule _).2.2.2]
  exact ⟨f,rfl⟩

theorem oscillator (s : Stream) :
    (∀t,run (row s) t (-7)=beat t) ↔ Quiet s := by
  constructor
  · intro h
    rcases either s with a|⟨i,a⟩
    · exact a
    have v := h (arrival i)
    rw [a.broken.1,a.broken.2] at v
    contradiction
  exact fun e t => steady e t _ (by decide)

end Rule30.Penta.Slant.Difference
