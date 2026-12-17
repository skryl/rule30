import Rule30.TrackGraftAlign

/-! A single 101-bit period on the left, and blank on the right.
The cut in the fixed left word depends on the available time and
is independent of every letter of data. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 3000

def seam (t : Nat) := 213+118*t
def extent (t : Nat) := seam t+(101-(seam t+90+9*t)%101)
def firstSite (d : Nat) : Int := ↑(endTime d)-↑(extent (leadTime d))
def afterSite (d n : Nat) : Int := ↑(span (d+1) n)-↑(endTime d)-16
def fixed : Period := ⟨List.ofFn (fun i : Fin 101 => cycle i.val),by rw [List.length_ofFn];decide⟩

theorem western (t n : Nat) (l : seam t≤n) :
    TrackBrake.prior schedule t n=cycle (n+90+9*t) := by
  induction t generalizing n with
  | zero =>
    unfold seam at l
    rw [TrackBrake.prior,schedule,scene,if_pos (by omega),RightMemory.seed,if_pos (by omega)]
    change cycle _=_
    rw [wraps,show (-(83-↑n+130:Int)).toNat%101=(n+90+9*0)%101 by omega,←wraps]
  | succ t ih =>
    rw [TrackBrake.prior,show n+90+9*(t+1)=n+(90+9*t)+9 by omega]
    apply sync_tail _ (seam t) _ _ n (by unfold seam at *;omega)
    intro i a
    rw [ih _ a,Nat.add_assoc]

theorem boundary (d : Nat) : firstSite d< -↑(endTime d)-16 := by
  unfold firstSite extent seam
  rw [spacing]
  omega

theorem left_period (d : Nat) (w : Data) (j : Int) (l : j<firstSite d) :
    mount d w j=fixed.read (firstSite d-j-1).toNat := by
  have r := boundary d
  have a : seam (leadTime d)≤(-1-(j-↑(endTime d))).toNat := by
    unfold firstSite extent at l;omega
  rw [mount,if_pos (by omega),frontRow,if_pos (by omega),western _ _ a,wraps]
  have m : (extent (leadTime d)+90+9*leadTime d)%101=0 := by unfold extent;omega
  have r0 (n : Nat) : fixed.read n=cycle (n%101) := by
    simp only [fixed,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [r0]
  apply congrArg cycle
  unfold firstSite at l ⊢
  omega

theorem last_bound (d n : Nat) : -↑(endTime d)-16≤afterSite d n := by
  unfold afterSite;omega

theorem right_blank (d : Nat) (w : Data) (j : Int) (r : afterSite d w.length≤j) :
    mount d w j=false := by
  have l := last_bound d w.length
  rw [mount,if_neg (by omega),finite _ _ _ (by unfold afterSite at r;omega)]

def tape (d : Nat) (w : Data) :=
  List.ofFn (fun i : Fin (afterSite d w.length-firstSite d).toNat =>
    mount d w (firstSite d+i.val))

def pack (f : Word → Nat × Data) : Encoding where
  left := fixed
  right := ⟨[false],by decide⟩
  start u := firstSite (f u).1
  data u := tape (f u).1 (f u).2

theorem literal (f : Word → Nat × Data) (u : Word) :
    (pack f).row u=mount (f u).1 (f u).2 := by
  funext j
  simp only [Encoding.row,pack,tape,List.length_ofFn]
  split
  · rename_i a;exact (left_period _ _ _ a).symm
  split
  · rename_i a
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show firstSite (f u).1+↑(j-firstSite (f u).1).toNat=j by omega]
  rw [right_blank _ _ _ (by omega)]
  simp [Period.read]

end Rule30.TrackGraft
