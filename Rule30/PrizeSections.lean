import Rule30.Sections
import Rule30.Cascade

/-!
Distinguish the residual functions of n raw right-edge steps.
Each digit holds two successive bits of the row, lower index second.
The predecessor in this scan is an input digit. This differs from
Diagonal.turn, whose predecessor is the preceding output digit.
We reuse Diagonal.send and the three carry classes from Sections.
-/
namespace Rule30.PrizeSections
open Diagonal Diagonal.Sections

variable {n m i : Nat} {a b : List Key} {u v : Tape}

/-- One right-moving-frame update, with the predecessor class supplied at the cut. -/
def feed (k : Key) (x : Tape) : Tape
  | 0 => send (x 0) (digit k)
  | j+1 => send (x (j+1)) (x j)

/-- Chronological carry history. -/
def drive : List Key → Tape → Tape
  | [],x => x
  | k::ks,x => drive ks (feed k x)

private def back (k : Key) (x : Tape) : Tape
  | 0 => takeBack (x 0) (digit k)
  | j+1 => takeBack (x (j+1)) (back k x j)

private theorem onto (k : Key) (x : Tape) : feed k (back k x) = x := by
  have inv (a q : Digit) : send (takeBack a q) q = a := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  funext j
  cases j <;> rw [feed,back,inv]

private theorem front (x : Tape) (j : Nat) (k : Key)
    (blank : ∀ i > j, x i = zero) (ks : List Key) (hit : classify (x j) = k) :
    classify (drive ks x (j+ks.length)) = k := by
  induction ks generalizing x j with
  | nil => exact hit
  | cons l ls ih =>
    rw [drive,List.length_cons,show j+(ls.length+1)=j+1+ls.length by omega]
    apply ih
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rw [feed,blank _ (by omega),blank _ (by omega)];rfl
    have pass (q : Digit) : classify (send zero q) = classify q := by
      rcases q with ⟨s,t⟩
      cases s <;> cases t <;> rfl
    rw [feed,blank _ (by omega),pass,hit]

private theorem first (k : Key) (ks : List Key) :
    classify (drive (k::ks) (fun _ => zero) ks.length) = k := by
  rw [drive]
  rw [← Nat.zero_add ks.length]
  apply front
  · intro i hi
    cases i with
    | zero => omega
    | succ => rfl
  · cases k <;> rfl

/-- Two distinct words of n boundary classes act differently already
on n following pairs. The leading propagation on a blank suffix
recovers the first class. Bijectivity lets us remove that step. -/
theorem free (ha : a.length = n) (hb : b.length = n)
    (agree : ∀ x, Same n (drive a x) (drive b x)) : a = b := by
  induction a generalizing b n with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simp at ha; omega)).symm
  | cons k ks ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons l ls =>
      simp only [List.length_cons] at ha hb
      have h := congrArg classify (agree (fun _ => zero) ks.length (by omega))
      rw [first,show ks.length=ls.length by omega,first] at h
      subst l
      apply congrArg (List.cons k)
      apply ih (n:=ks.length) rfl (by omega)
      intro x j hj
      have eq := agree (back k x) j (by omega)
      rwa [drive,drive,onto] at eq

private theorem known (same : Same n u v) (ks : List Key) : Same n (drive ks u) (drive ks v) := by
  induction ks generalizing u v with
  | nil => exact same
  | cons k ks ih =>
    apply ih
    intro j small
    cases j with
    | zero => rw [feed,feed,same _ small]
    | succ => rw [feed,feed,same _ small,same _ (by omega)]

/-- The next input pair's history and its final output. -/
def push : List Key → Digit → List Key
  | [],_ => []
  | k::ks,x => classify x :: push ks (send x (digit k))

def output : List Key → Digit → Digit
  | [],x => x
  | k::ks,x => output ks (send x (digit k))

theorem step (ks : List Key) (x : Tape) :
    drive ks x 0 = output ks (x 0) ∧
    drop (drive ks x) 1 = drive (push ks (x 0)) (drop x 1) := by
  induction ks generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    have cut : drop (feed k x) 1 = feed (classify (x 0)) (drop x 1) := by
      have same (p q : Digit) : send p (digit (classify q)) = send p q := by
        rcases q with ⟨s,t⟩
        cases s <;> cases t <;> rfl
      funext j
      cases j with
      | zero => exact (same _ _).symm
      | succ j =>
        rw [drop,Nat.add_comm 1 (j+1),feed,feed,drop,drop,Nat.add_comm 1 j,Nat.add_comm 1 (j+1)]
    rw [drive,(ih _).1,(ih _).2,feed,cut,output,push,drive]
    exact ⟨rfl,rfl⟩

def scan : List Key → List Digit → List Key
  | ks,[] => ks
  | ks,x::w => scan (push ks x) w

def start (n : Nat) := List.replicate n Key.reflect

def register (n : Nat) (w : List Digit) := scan (start n) w

def join : List Digit → Tape → Tape
  | [],x,i => x i
  | p::_,_,0 => p
  | _::w,x,i+1 => join w x i

private theorem split (ks : List Key) (w : List Digit) (x : Tape) :
    drop (drive ks (join w x)) w.length = drive (scan ks w) x := by
  induction w generalizing ks with
  | nil => funext i; simp [drop,join,scan]
  | cons p w ih =>
    have tail : drop (join (p::w) x) 1 = join w x := by
      funext i
      rw [drop,Nat.add_comm,join]
    have h (y : Tape) : drop y (p::w).length = drop (drop y 1) w.length := by
      funext i
      rw [drop,drop,drop,List.length_cons,show w.length+1+i=1+(w.length+i) by omega]
    rw [h,(step _ _).2,tail,join,ih,scan]

private theorem scan_length (ks : List Key) (w : List Digit) : (scan ks w).length = ks.length := by
  have sz (u : List Key) (x : Digit) : (push u x).length = u.length := by
    induction u generalizing x with
    | nil => rfl
    | cons k ks ih => simp [push, ih]
  induction w generalizing ks with
  | nil => rfl
  | cons p w ih => rw [scan,ih,sz]

theorem register_length (n : Nat) (w : List Digit) : (register n w).length = n := by
  rw [register,scan_length,start,List.length_replicate]

/-- The physical output at time t grouped from the right edge in pairs. -/
def pairs (x : Row) (t : Nat) : Tape := fun j =>
  (Cascade.frame x 0 t (2*j+1), Cascade.frame x 0 t (2*j))

private theorem raw_step {x : Row} (blank : ∀ j > 0, x j = false) (t : Nat) :
    pairs x (t+1) = feed .reflect (pairs x t) := by
  funext j
  cases j with
  | zero =>
    simp only [pairs,feed,send,digit,zero,localRule,Int.natCast_zero,
      Int.mul_zero,Int.add_zero,Int.zero_add,Cascade.update]
    rw [show (1:Int)-1=0 by omega,Cascade.ahead x 0 blank t (1-2) (by omega),
      Cascade.ahead x 0 blank t (0-1) (by omega),Cascade.ahead x 0 blank t (0-2) (by omega)]
  | succ j =>
    simp only [pairs,feed,send,localRule,Cascade.update]
    congr 5 <;> omega

/-- The initial n-step register consists of n blank right neighbors. -/
theorem physical {x : Row} (blank : ∀ j > 0, x j = false) (n : Nat) :
    pairs x n = drive (start n) (pairs x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last (ks : List Key) (x : Tape) :
        drive (ks ++ [.reflect]) x = feed .reflect (drive ks x) := by
      induction ks generalizing x with
      | nil => rfl
      | cons => rw [List.cons_append,drive,drive]; apply_assumption
    rw [raw_step blank,ih,start,start,List.replicate_succ',last]

/-- Feed a finite list of pairs, followed by blanks. The input starts
at physical site zero and goes left. -/
def pad (w : List Digit) := join w (fun _ => zero)

def seed (w : List Digit) (j : Int) :=
  if 0 < j then false else
    let i := (-j).toNat
    let p := pad w (i/2)
    if i%2=0 then p.2 else p.1

private theorem seeded (w : List Digit) : pairs (seed w) 0 = pad w := by
  funext j
  have hi : (-(0+(↑(0:Nat):Int)-(2*↑j+1))).toNat = 2*j+1 := by omega
  have lo : (-(0+(↑(0:Nat):Int)-2*↑j)).toNat = 2*j := by omega
  simp only [pairs,Cascade.frame,run,seed,if_neg (show ¬0<(0+(↑(0:Nat):Int)-(2*↑j+1)) by omega),
    if_neg (show ¬0<(0+(↑(0:Nat):Int)-2*↑j) by omega),hi,lo]
  rw [show (2*j+1)/2=j by omega,show (2*j)/2=j by omega,
      if_neg (show ¬(2*j+1)%2=0 by omega),if_pos (show (2*j)%2=0 by omega)]

private theorem join_append (w z : List Digit) (x : Tape) :
    join (w++z) x = join w (join z x) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [List.cons_append,join,join,ih]

/-- Output pairs after the cut, on a finite prefix and continuation. -/
def after (n : Nat) (w z : List Digit) := drop (pairs (seed (w++z)) n) w.length

theorem residual (n : Nat) (w z : List Digit) :
    after n w z = drive (register n w) (pad z) := by
  have blank : ∀ j > 0, seed (w++z) j = false := fun j h => by simp [seed,h]
  rw [after,physical blank,seeded,pad,join_append,split]
  rfl

private theorem pad_eq (w : List Digit) (j : Nat) : pad w j = w[j]?.getD zero := by
  induction w generalizing j with
  | nil => simp [pad,join]
  | cons p w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem finite_seed (w : List Digit) (j : Int) (ext : 0 < j ∨ j ≤ -2*(w.length:Int)) :
    seed w j = false := by
  rw [seed]
  split
  · rfl
  dsimp only
  rw [pad_eq,List.getElem?_eq_none (by omega)]
  split <;> rfl

/-- Two prefixes have identical residuals if and only if their registers
agree. It suffices to compare continuations of exactly n pairs. -/
theorem equivalent (n : Nat) (v w : List Digit) :
    (∀ z : List Digit, z.length = n → Same n (after n v z) (after n w z)) ↔
      register n v = register n w := by
  constructor
  · intro agree
    apply free (register_length n v) (register_length n w)
    intro x i small
    let z := List.ofFn (fun j : Fin n => x j.val)
    have len : z.length = n := List.length_ofFn
    have eq : Same n x (pad z) := by
      intro j lt
      rw [pad_eq,List.getElem?_eq_getElem (show j < z.length by omega)]
      simp [z,List.getElem_ofFn]
    have same := agree z len i small
    rw [residual,residual] at same
    exact (known eq _ i small).trans (same.trans (known eq _ i small).symm)
  · intro same z _ i _
    rw [residual,residual,same]

theorem distinguish {v w : List Digit} (ne : register n v ≠ register n w) :
    ∃ z : List Digit, z.length = n ∧ ∃ i < n, after n v z i ≠ after n w z i := by
  apply Classical.byContradiction
  intro absent
  apply ne
  apply (equivalent n v w).mp
  intro z len i lt
  exact Classical.byContradiction fun e => absent ⟨z,len,i,lt,e⟩

/-- Extend an n-step history at one more initial input pair. The
result contains n+1 classes, including the new pair at time zero. -/
def expand : List Key → Digit → List Key
  | [],x => [classify x]
  | k::ks,x => classify x :: expand ks (send x (digit k))

/-- Generate all possible states without minimizing any transducers. -/
def Reach : Nat → List Key → Prop
  | 0,w => w=[]
  | n+1,w => ∃ ks x, Reach n ks ∧ w=expand ks x

private theorem push_extra (ks : List Key) (k : Key) (x : Digit) :
    push (ks++[k]) x = expand ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons l ls ih => rw [List.cons_append,push,expand,ih]

private theorem extra (ks : List Key) (x : Digit) :
    ∃ k, expand ks x = push ks x ++ [k] := by
  induction ks generalizing x with
  | nil => exact ⟨_,rfl⟩
  | cons l ls ih =>
    obtain ⟨k,eq⟩ := ih (send x (digit l))
    exact ⟨k,by rw [expand,push,eq,List.cons_append]⟩

private theorem scan_extra (ks : List Key) (k : Key) (w : List Digit) :
    ∃ l, scan (ks++[k]) w = scan ks w ++ [l] := by
  induction w generalizing ks k with
  | nil => exact ⟨k,rfl⟩
  | cons x w ih =>
    obtain ⟨j,eq⟩ := extra ks x
    rw [scan,scan,push_extra,eq]
    exact ih _ _

theorem register_append (n : Nat) (w : List Digit) (x : Digit) :
    register (n+1) (w++[x]) = expand (register n w) x := by
  have app (ks : List Key) (u : List Digit) :
      scan ks (u++[x]) = push (scan ks u) x := by
    induction u generalizing ks with
    | nil => rfl
    | cons p u ih => rw [List.cons_append,scan,scan,ih]
  obtain ⟨k,h⟩ := scan_extra (start n) .reflect w
  have init : start (n+1) = start n ++ [.reflect] := List.replicate_succ'
  rw [register,register,init,app,h,push_extra]

theorem reachable (n : Nat) (w : List Digit) : Reach n (register n w) := by
  induction n generalizing w with
  | zero => exact List.eq_nil_of_length_eq_zero (register_length 0 w)
  | succ n ih =>
    have blank (i : Nat) : expand (start i) zero = start (i+1) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change Key.reflect :: expand (start i) zero = Key.reflect :: start (i+1)
        rw [ih]
    have casesW : w=[] ∨ ∃ u x, w=u++[x] := by
      have h := List.reverse_reverse w
      cases e : w.reverse with
      | nil => rw [e] at h; exact Or.inl h.symm
      | cons x u => rw [e,List.reverse_cons] at h; exact Or.inr ⟨_,_,h.symm⟩
    rcases casesW with rfl|⟨u,x,rfl⟩
    · exact ⟨_,zero,ih [],(blank _).symm⟩
    exact ⟨_,x,ih u,register_append _ _ _⟩

/-- All reachable states already occur at the cut after n input pairs. -/
theorem reachable_iff : Reach n a ↔ ∃ w : List Digit, w.length = n ∧ register n w = a := by
  constructor
  · intro hit
    induction n generalizing a with
    | zero =>
      rw [Reach] at hit
      exact ⟨[],rfl,hit.symm⟩
    | succ n ih =>
      rw [Reach] at hit
      obtain ⟨ks,x,earlier,rfl⟩ := hit
      obtain ⟨w,len,rfl⟩ := ih earlier
      exact ⟨w++[x],by simp [len],register_append ..⟩
  · rintro ⟨w,_,rfl⟩
    exact reachable _ _

/-- Any message used to continue the output past a cut must distinguish
all reachable histories. Even a fixed cut and a fixed continuation length
of n pairs suffice for the lower bound. -/
theorem message {α : Type} (code : List Digit → α) (decode : α → List Digit → Tape)
    (exactOn : ∀ w : List Digit, w.length = n → ∀ z : List Digit, z.length = n →
      Same n (decode (code w) z) (after n w z))
    {v w : List Digit} (lv : v.length = n) (lw : w.length = n) (eq : code v = code w) :
    register n v = register n w := by
  apply (equivalent n v w).mp
  intro z len i small
  rw [←exactOn v lv z len i small,←exactOn w lw z len i small,eq]

/-- The first nonblank class, with a separate code for the blank history. -/
def label : List Key → Nat
  | [] => 0
  | .reflect::ks => label ks + 2
  | .add::_ => 0
  | .complement::_ => 1

private theorem delay (ks : List Key) : label (expand ks zero) = label ks + 2 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | reflect =>
      change label (expand ks zero) + 2 = label ks + 2 + 2
      rw [ih]
    | add => cases ks <;> rfl
    | complement => cases ks <;> rfl

private theorem appears (le : i ≤ 2*n) :
    ∃ w : List Digit, w.length = n ∧ label (register n w) = i := by
  induction n generalizing i with
  | zero =>
    rw [show i=0 by omega]
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    have append {j : Nat} (small : j ≤ 2*n) (x : Digit)
        (value : ∀ ks, label ks = j → label (expand ks x) = i) :
        ∃ w : List Digit, w.length = n+1 ∧ label (register (n+1) w) = i := by
      obtain ⟨v,sz,eq⟩ := ih small
      refine ⟨v++[x],by simp [sz],?_⟩
      rw [register_append]
      exact value _ eq
    rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with rfl|rfl|large
    · apply append (Nat.zero_le _) (digit .add)
      intro ks _
      cases ks <;> rfl
    · apply append (Nat.zero_le _) (digit .complement)
      intro ks _
      cases ks <;> rfl
    apply append (by omega : i-2 ≤ 2*n) zero
    intro ks eq
    rw [delay,eq]
    omega

/-- A linear lower bound for every n, with two distinguishable first
arrivals at every position and one blank register. -/
theorem states (code : List Digit → Fin m) (decode : Fin m → List Digit → Tape)
    (exactOn : ∀ w : List Digit, w.length = n → ∀ z : List Digit, z.length = n →
      Same n (decode (code w) z) (after n w z)) : 2*n+1 ≤ m := by
  apply Nat.le_of_not_lt
  intro small
  let pick (i : Nat) := appears (n:=n) (Nat.min_le_right i (2*n))
  let w (i : Nat) := Classical.choose (pick i)
  have hit (i : Nat) : (w i).length = n ∧ label (register n (w i)) = min i (2*n) :=
    Classical.choose_spec (pick i)
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate m (fun k => (code (w k)).val)
    (fun k => (code (w k)).isLt)
  have same := message code decode exactOn (hit i).1 (hit j).1 (Fin.ext eq)
  have clash := congrArg label same
  rw [(hit i).2,(hit j).2] at clash
  omega

/-- Use the same state set with the raw input bits presented one at a
time, starting at the right end. -/
def update (k : Key) (s : Bool) := localRule s (digit k).1 (digit k).2

def bitStep : List Key → Bool → List Key
  | [],_ => []
  | k::ks,s => classify (s,(digit k).1) :: bitStep ks (update k s)

def bitOutput : List Key → Bool → Bool
  | [],s => s
  | k::ks,s => bitOutput ks (update k s)

private theorem top (s t : Bool) : (digit (classify (s,t))).1 = s := by
  cases s <;> cases t <;> rfl

private theorem advance (s t v : Bool) :
    update (classify (s,t)) v = localRule v s t := by
  cases s <;> cases t <;> cases v <;> rfl

/-- Both the next state and the output agree with the paired scan. -/
theorem two_bits (ks : List Key) (s t : Bool) :
    bitStep (bitStep ks t) s = push ks (s,t) ∧
    (bitOutput (bitStep ks t) s,bitOutput ks t) = output ks (s,t) := by
  induction ks generalizing s t with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    simp only [bitStep,bitOutput,top,advance,push,output]
    exact ⟨congrArg (List.cons _) (ih _ _).1,(ih _ _).2⟩

private theorem move (ks : List Key) (s t v : Bool) :
    bitStep (expand ks (s,t)) v = expand (bitStep ks t) (v,s) := by
  induction ks generalizing s t v with
  | nil => simp only [expand,bitStep,top]
  | cons k ks ih =>
    simp only [expand,bitStep,top,advance]
    rw [show send (s,t) (digit k) = (localRule s t (digit k).1,update k t) from rfl,ih]
    have next : send (v,s) (digit (classify (t,(digit k).1))) =
        (localRule v s t,localRule s t (digit k).1) := by
      cases k <;> cases t <;> cases s <;> cases v <;> rfl
    rw [next]

/-- A cut through a pair needs no additional states. -/
theorem bit_closed (hit : Reach n a) (v : Bool) : Reach n (bitStep a v) := by
  induction n generalizing a v with
  | zero =>
    rw [Reach] at hit
    rw [hit];rfl
  | succ n ih =>
    rw [Reach] at hit
    obtain ⟨ks,⟨s,t⟩,prev,rfl⟩ := hit
    exact ⟨_,(v,s),ih prev t,move ks s t v⟩

end Rule30.PrizeSections
