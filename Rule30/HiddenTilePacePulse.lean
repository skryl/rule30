import Rule30.HiddenTilePaceHot

/-!
One changed bit brings a front through an arbitrary list of pieces.
At the terminal ray the first departure gives consecutive zeros.
-/
namespace Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def Installed (x : Row) (j : Int) (bs : List Piece) :=
  Cold x j 0 bs ∧ Strip x j 234 (initial false)

variable {x : Row} {j : Int} {bs : List Piece}

theorem Installed.approach (h : Installed x j bs) (t : Nat) (ht : t≤68) :
    Cold (frame x t) j t bs ∧ Strip (frame x t) j (234-2*t) (seedRun false t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨c,w⟩ := ih (by omega)
    obtain ⟨l,g⟩ := guard false ⟨t,ht⟩
    refine ⟨c.next (w.trim l g),?_⟩
    rw [show 234-2*(t+1)=234-2*t-2 by omega]
    exact w.next

theorem Installed.wake (h : Installed x j bs) : Hot (frame x 68) j bs := by
  obtain ⟨c,g⟩ := h.approach 68 (by decide)
  have ok : 4<seam.count ∧ seam.width 4≤234-2*68 ∧
      (seedRun false 68)%2^(seam.width 4)=seam.value 4 := by decide +kernel
  exact ⟨c.phase_eq (by decide),4,ok.1,g.trim ok.2.1 ok.2.2⟩

theorem complete (bs : List Piece) : (ticks bs+offset bs)%17=0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [ticks,offset];have := reset b;omega

def packet (b : Bool) : List Piece :=
  if b then List.replicate 12 short++[middle,long]
  else List.replicate 4 short++List.replicate 6 long

theorem sizes (b : Bool) :
    width (packet b)=828 ∧ ticks (packet b)=714+17*b.toNat ∧ offset (packet b)%17=0 := by
  cases b <;> decide +kernel

def path : List Bool → List Piece
  | [] => []
  | b::w => packet b++path w

theorem width_append (u v : List Piece) : width (u++v)=width u+width v := by
  induction u with
  | nil => simp [width]
  | cons b u ih => simp [width,ih,Nat.add_assoc]

theorem ticks_append (u v : List Piece) : ticks (u++v)=ticks u+ticks v := by
  induction u with
  | nil => simp [ticks]
  | cons b u ih => simp [ticks,ih,Nat.add_assoc]

theorem offset_append (u v : List Piece) : offset (u++v)=offset u+offset v := by
  induction u with
  | nil => simp [offset]
  | cons b u ih => simp [offset,ih,Nat.add_assoc]

theorem length (w : List Bool) : width (path w)=828*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [path,width_append,(sizes b).1,ih,List.length_cons];omega

theorem duration (w : List Bool) : ticks (path w)=714*w.length+17*w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [path,ticks_append,(sizes b).2.1,ih,List.length_cons,List.count_cons]
    cases b <;> simp <;> omega

end Rule30.HiddenTile.Pace
