import Rule30.CyclicScanCountRun

/-! At every earlier trial a single, freely evolving physical site can launch the same alarm. The genuine positive trial has that bit set already. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def trial (n i : Nat) := 204+7140*n+1326*i

variable {w : List Bool} {r i : Nat}
theorem split (w : List Bool) (a b : Nat) :
    Balance.pieces (a+b) w=Balance.part w (17*a)++(Balance.blanks (17*b)++Balance.tail) := by
  unfold Balance.pieces Balance.line Balance.part Balance.blanks
  rw [Nat.mul_add,←Balance.concat]
  simp only [List.append_assoc]

theorem waiting (l : i<r) (d : i<w.count true) :
    Idle (run (Balance.board r w) (trial w.length i)) := by
  let t := trial w.length i
  let u := Balance.part w (17*i)
  let v := Balance.blanks (17*(r-i))++Balance.tail
  have h := Balance.installed r w
  have s : Balance.pieces r w=u++v := by
    have a := split w i (r-i)
    rw [Nat.add_sub_of_le (by omega)] at a
    exact a
  rw [s] at h
  have z : Pace.width u=8280*w.length+78*(17*i) ∧
      ticks u=7140*w.length+170*w.count true+68*(17*i) ∧ offset u%17=0 :=
    Balance.shape w _
  obtain ⟨j,p,bs,c,e,_,f⟩ := h.slice t (by unfold t trial;omega)
  have a := c.endOf.phase_eq (q:=0) (by unfold t trial at *;omega)
  have x : j-↑(Pace.width bs)=294-↑t := by
    unfold Balance.launch Balance.port Balance.time at e
    unfold t trial;omega
  rw [x] at a
  let prefixPieces := Balance.blanks 3++(Balance.blanks 14++[middle])
  have m : v=prefixPieces++(Balance.blanks (17*(r-i)-17)++[middle,middle]) := by
    have y : v=Balance.blanks 17++(Balance.blanks (17*(r-i)-17)++Balance.tail) := by
      unfold v Balance.blanks
      rw [←List.append_assoc,Balance.concat,show 17+(17*(r-i)-17)=17*(r-i) by omega]
    rw [y]
    have a : Balance.blanks 17++[middle]=prefixPieces := rfl
    rw [←a,List.append_assoc]
    unfold Balance.blanks Balance.tail
    generalize 17*(r-i)-17=n
    have b : List.replicate n middle++[middle]=middle::List.replicate n middle := by
      rw [show [middle]=List.replicate 1 middle by rfl,Balance.concat,
        List.replicate_succ]
    rw [show [middle,middle,middle]=[middle]++[middle,middle] by rfl,←List.append_assoc
      (List.replicate n middle),b,List.cons_append]
    rfl
  rw [m] at a
  have f := Balance.strip a
  rw [show Pace.width prefixPieces=1404 by decide] at f
  apply Balance.cold
  rw [show Pace.width (Balance.blanks 3++(Balance.blanks 14++[middle]))=1404 by decide]
  intro b hb
  have g := f b hb
  rw [←Balance.upper _ _ _ _ (by
    unfold t trial Balance.port Balance.time;omega),frame,
    show (294:Int)-↑t-↑(1404:Nat)+↑b+↑t=294-↑(1404:Nat)+↑b by omega] at g
  exact g

theorem due (l : i<r) (d : w.count true=i) :
    run (Balance.board r w) (trial w.length i) 149=true := by
  have h := Balance.installed r w
  have s : Balance.pieces r w=Balance.part w (17*i+2)++
      (Balance.blanks (17*(r-i)-2)++Balance.tail) := by
    unfold Balance.pieces Balance.line Balance.part Balance.blanks
    rw [List.append_assoc,List.append_assoc,←List.append_assoc (List.replicate (17*i+2) middle),
      Balance.concat,show 17*i+2+(17*(r-i)-2)=17*r by omega]
  rw [s] at h
  have g := h.travel.word
  have z := Balance.shape w (17*i+2)
  rw [z.1,z.2.1,show 68+(7140*w.length+170*w.count true+68*(17*i+2))=trial w.length i
    by unfold trial;omega] at g
  have a := g 11 (by decide)
  rw [←Balance.upper _ _ _ _ (by
    unfold Balance.launch Balance.port Balance.time;omega),frame,
    show Balance.launch r w.length-↑(8280*w.length+78*(17*i+2))+↑(11:Nat)+
      ↑(trial w.length i)=149 by
        unfold trial Balance.launch Balance.port Balance.time;omega] at a
  exact a.trans (by decide)

end Rule30.CyclicScan.Count
