import Rule30.MovingReelMarchEcho

/-!
A checked strip can widen as the original active bits recede
into the eastern payload. The mask may drop at most one eastern
cell per tick, and both unknown neighbors are included.
-/
namespace Rule30.MovingReel.March.Echo
open Drive (Command)
open Fifo (trim advance)
open Center.Reverse (word)
open ForwardLoom.Braid (view)

def verify (c : Command) (mask n v : Nat) (t w : Nat) : Nat → List Nat → Bool
  | 0,s => decide (n≤w) && s.all (fun x=>x%2^n == v)
  | k+1,s =>
    (c.left.testBit t || s.all (fun x=>x.testBit 0 == c.low.testBit t)) &&
    verify c mask n v (t+1) (trim mask t w) k (s.flatMap (advance c mask t w)).eraseDups

abbrev Good (c : Command) (m x n v mask : Nat) :=
  verify c mask n v 0 (13+m) 26 [c.arm%8192+8192*x]=true

def Inside (c : Command) (mask n v : Nat) (x : Row) (t : Nat) :=
  ∃w s,word x (-13) w∈s ∧ verify c mask n v t w (26-t) s=true

variable {p z : Row} {c : Command} {t m n x v mask : Nat}

theorem room {w k : Nat} {s : List Nat} (h : verify c mask n v t w k s=true) : n≤w := by
  induction k generalizing t w s with
  | zero =>
    rw [verify,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  | succ k ih =>
    rw [verify,Bool.and_eq_true] at h
    have f := ih h.2
    unfold trim at f
    split at f <;> omega

theorem Inside.next (b : 0<n) (l : t<26) (h : Inside c mask n v z t) (e : z (-14)=c.left.testBit t) :
    (c.left.testBit t=true ∨ z (-13)=c.low.testBit t) ∧ Inside c mask n v (step z) (t+1) := by
  obtain ⟨w,s,g,d⟩ := h
  have f := room d
  rw [show 26-t=26-(t+1)+1 by omega,verify,Bool.and_eq_true] at d
  refine ⟨?_,_,_,?_,d.2⟩
  · rcases Bool.or_eq_true_iff.mp d.1 with u|u
    · exact .inl u
    have a := List.all_eq_true.mp u _ g
    rw [beq_iff_eq,Center.word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero] at a
    exact .inr a
  have r : trim mask t w≤w := by unfold trim;split <;> omega
  rw [←cropped _ _ _ w r,show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ r)]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.extend z (-13) w with a|a <;> simp only [a,advance,List.mem_cons] <;> simp

theorem Inside.finish (h : Inside c mask n v z 26) : word (view z (-13)) 0 n=v := by
  obtain ⟨w,s,g,d⟩ := h
  have f := room d
  rw [Nat.sub_self,verify,Bool.and_eq_true] at d
  have a := List.all_eq_true.mp d.2 _ g
  rw [beq_iff_eq,cropped _ _ _ _ f] at a
  rw [Center.words_equal (y:=z) (b:= -13) (fun i _=>by simp [view])]
  exact a


structure Segment where
  width : Nat
  value : Nat

def Has (z : Row) (x : Segment) := word z 0 x.width=x.value

def Runs (cs : List Command) (u v : Segment) :=
  ∀{p z : Row},West z (route cs p) → Has z u →
    West (station z cs.length) p ∧ Has (station z cs.length) v

def valid (u v : Segment) : List Command → List (Nat × Segment) → Bool
  | [],[] => decide (v.width≤u.width) && (u.value%2^v.width == v.value)
  | c::cs,(cut,w)::rest =>
    decide (0<w.width) && verify c cut w.width w.value 0 (13+u.width) 26
      [c.arm%8192+8192*u.value] && valid w v cs rest
  | _,_ => false

theorem applyStep (b : West z (field c p)) (a : word z 0 m=x)
    (l : 0<n) (g : Good c m x n v mask) :
    West (station z 1) p ∧ word (station z 1) 0 n=v := by
  have h := pass b (Inside c mask n v) (by
      intro k
      refine ⟨13+m,[c.arm%8192+8192*x],?_,g⟩
      rw [List.mem_singleton,joined,k,show (-13:Int)+↑(13:Nat)=0 by decide,a])
    (fun e i u=>i.next l e u)
  exact ⟨h.1,(h.2 26 (by decide)).1.finish⟩

theorem compose (z : Row) (a b : Nat) : station (station z a) b=station z (a+b) := by
  funext i
  rw [station,station,station,ForwardLoom.Braid.view_run,view,view,view,Nat.mul_add,run_add]
  congr 1
  unfold position;omega

variable {cs ds : List Command} {u y r : Segment} {ws : List (Nat × Segment)}

theorem sound (h : valid u y cs ws=true) : Runs cs u y := by
  induction cs generalizing ws u with
  | nil =>
    cases ws with
    | cons => contradiction
    | nil =>
      intro p z b a
      rw [valid,Bool.and_eq_true] at h
      rw [List.length_nil,show station z 0=z by funext i;simp [station,view,position,run]]
      refine ⟨b,?_⟩
      rw [Has,←cropped _ _ _ u.width (of_decide_eq_true h.1),show word z 0 u.width=u.value from a]
      exact eq_of_beq h.2
  | cons c cs ih =>
    cases ws with
    | nil => contradiction
    | cons a ws =>
      obtain ⟨m,w⟩ := a
      rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
      intro p z b a
      have g := applyStep (p:=route cs p) (c:=c) b
        (show word z 0 u.width=u.value from a) (of_decide_eq_true h.1.1) h.1.2
      have f := ih h.2 g.1 g.2
      rw [compose,Nat.add_comm 1] at f
      exact f

theorem Runs.join (a : Runs cs u y) (b : Runs ds y r) : Runs (cs++ds) u r := by
  intro p z w x
  rw [route,List.foldr_append] at w
  have e := a (p:=route ds p) w x
  have f := b e.1 e.2
  rw [compose] at f
  rw [List.length_append];exact f

end Rule30.MovingReel.March.Echo
