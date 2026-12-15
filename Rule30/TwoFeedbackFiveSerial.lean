import Rule30.TwoFeedbackFiveBands

/-!
One infinite initial tape, with no horizon, drives every prefix of
a Boolean input stream. Each negative cell is a constant, a copy or
an inverted copy of one input. The distinguished input sites are
positive copies. The register and all positions are independent of
the stream.
-/
namespace Rule30.Two.Feedback.Five.Serial
open Recurrent Routing.Op Dwell Packet

private def seek (i : Int) : Nat → Nat → Nat
  | k,0 => k
  | k,n+1 => if -57*↑(position (k+1))≤i then k else seek i (k+1) n

def index (i : Int) := seek i 0 (-i).toNat

private theorem found {i : Int} {k n : Nat} (hi : i < -57*↑(position k))
    (lo : -57*↑(position (k+n+1))≤i) : Band (seek i k n) i := by
  induction n generalizing k with
  | zero => rw [seek];exact ⟨lo,hi⟩
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨by assumption,hi⟩
    · exact ih (by omega) (by rwa [show k+1+n+1=k+(n+1)+1 by omega])

theorem located {i : Int} (h : i<0) : Band (index i) i := by
  have a := enough (0+(-i).toNat+1)
  exact found (by rw [position];omega) (by omega)

theorem unique {i : Int} {k : Nat} (a : Band k i) : index i=k := by
  have h := a.2
  have b := located (by omega : i<0)
  unfold Band at *
  rcases Nat.lt_trichotomy (index i) k with e|e|e
  · have q := monotone (show index i+1≤k by omega);omega
  · exact e
  · have q := monotone (show k+1≤index i by omega);omega

/-- The mask is independent of the stream. Only the single bit at
    the computed index is queried when generating an initial cell. -/
def mask (i : Int) := profile i ^^ isolated (position (index i)) true i

def tape (f : Input) : Row := fun i => profile i ^^ (mask i && f (index i))

theorem literal (f : Input) {i : Int} {k : Nat} (a : Band k i) :
    tape f i=isolated (position k) (f k) i := by
  have hi := a.2
  rw [tape,mask,unique a]
  cases f k with
  | false => rw [blank _ _ (by omega)];simp
  | true => simp

theorem positive (f : Input) (k : Nat) : tape f (site (position k))=f k := by
  rw [literal f (here k),raw]

theorem initial (f : Input) (n : Nat) (y : Row) :
    Pins (tape f) (57*position n) (load (program f n) y) := by
  intro i lo hi
  have a := located hi
  have e : index i<n := by
    by_cases h : n≤index i
    · have b := monotone h
      have q := a.2
      omega
    omega
  rw [literal f a,inside y e a]

def start (f : Input) (s : State) : Row := fun i =>
  if i<0 then tape f i else if i<8 then (packet s).testBit i.toNat else false

def words (f : Input) (n : Nat) := (List.range n).map f

theorem words_step (f : Input) (n : Nat) : words f (n+1)=words f n++[f n] := by
  rw [words,List.range_succ,List.map_append,words];rfl

private theorem rotate (s : State) (n : Nat) (e : n%5=0) :
    eval (List.replicate n false) s=s := by
  have a (t : State) : eval (List.replicate 5 false) t=t := by decide +revert +kernel
  have h (k : Nat) : eval (List.replicate (5*k) false) s=s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,repeat_add,compose,ih,a]
  rw [← show 5*(n/5)=n by omega]
  exact h _

theorem semantic (f : Input) (n : Nat) (s : State) :
    eval (program f n) s=eval (words f n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [program,compose,ih,words_step,compose,segment,eval,rotate _ _ (pause_multiple _)]
    rfl

private theorem prepared (f : Input) (n : Nat) (s : State) :
    ∃ y, Live (start f s) (program f n) y s := by
  let y : Row := fun i =>
    if i<0 then
      let m := n+(-i).toNat
      let v := (program f m).drop (position n)
      load v profile i
    else false
  refine ⟨y,?_,?_⟩
  · intro i hi
    let m := n+(-i).toNat
    have h := enough m
    have g := initial f m profile i (by unfold m at *;omega) hi
    obtain ⟨u,e⟩ := longer f (by unfold m;omega : n≤m)
    rw [e,Dwell.append] at g
    rw [start,if_pos hi,g]
    refine Dwell.preserve (program f n) (n:=(-i).toNat) ?_ i (by omega) hi
    intro j lo hj
    let l := n+(-j).toNat
    have hm : l≤m := by unfold l m;omega
    obtain ⟨v,a⟩ := longer f (by unfold l;omega : n≤l)
    obtain ⟨w,b⟩ := longer f hm
    rw [a,List.append_assoc,e] at b
    have c := List.append_cancel_left b
    have lv : v.length=position l-position n := by
      have t := length f l
      rw [a,List.length_append,length] at t
      omega
    unfold y
    rw [if_pos hj]
    change _=load ((program f l).drop (position n)) profile j
    rw [a,← length f n,List.drop_left,c,Dwell.append]
    have z (d t : Nat) : position d+t≤position (d+t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show d+(t+1)=d+t+1 by omega]
        have u := progress (d+t)
        omega
    have q := z n (-j).toNat
    exact Dwell.fixed v _ _ j (by unfold l at *;omega) hj
  intro i hi
  rw [start,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

/-- Before every instruction the physical data return to one of the
    same five eight-cell words. The new instruction is one actual cell. -/
theorem visit (f : Input) (s : State) (k : Nat) :
    let r := frame (start f s) (3*position k)
    r (-1)=f k ∧ Has r 0 8 (packet (eval (words f k) s)) := by
  obtain ⟨y,v⟩ := prepared f (k+1) s
  rw [program] at v
  have e := v.execute
  rw [length,semantic,segment] at e
  exact ⟨e.command,e.data⟩

end Rule30.Two.Feedback.Five.Serial
