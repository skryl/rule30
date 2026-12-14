import Rule30.StationaryAlarm

namespace Rule30.Latched
open Center Center.Reverse Center.Masks Center.Cycle

def command := 99007
def answer (b : Bool) := if b then 64645 else 64640

def read (w t : Nat) := w.testBit (t%17)

private def turn (w : Nat) :=
    ((w >>> 1) &&& (2^16-1)) ||| ((w &&& 1) <<< 16)

private theorem turn_ok (w t : Nat) : read (turn w) t = read w (t+1) := by
  rw [read,read,turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases lt : t%17 < 16
  · rw [decide_eq_true lt,decide_eq_false (by omega : ¬16≤t%17),
      show 1+t%17=(t+1)%17 by omega]
    simp
  have e : t%17=16 := by omega
  rw [e,show (t+1)%17=0 by omega]
  simp

private def inverse (w : Nat × Nat) := (turn w.1 ^^^ (w.1 ||| w.2), w.1)
def state : Nat → Nat × Nat
  | 0 => (command, answer false)
  | n+1 => inverse (state n)

def col (n t : Nat) := read (state n).1 t

theorem backward (n t : Nat) :
    col (n+1) t = localRule (col n (t+1)) (col n t) (read (state n).2 t) := by
  simp only [col,state,inverse,localRule]
  rw [←turn_ok]
  simp only [read,Nat.testBit_xor,Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem loop : state 1112=state 296 := by decide +kernel

theorem periodic (n : Nat) (h : 296 ≤ n) : state (n+816) = state n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact loop
  | succ j ih => rw [←Nat.add_assoc,Nat.succ_add]; exact congrArg inverse ih

def Left (x : Row) (t : Nat) := ∀ n : Nat, x (-(n:Int)) = col n t

private theorem feedback (b : Bool) (t : Nat) :
    localRule (col 0 (t+1)) (col 0 t) (read (answer false) t) =
    localRule (col 0 (t+1)) (col 0 t) (read (answer b) t) := by
  have h : ∀ u : Fin 17, ∀ d : Bool,
      (command.testBit u.val || (answer false).testBit u.val) =
      (command.testBit u.val || (answer d).testBit u.val) := by decide +kernel
  exact congrArg (fun z => col 0 (t+1) ^^ z) (h ⟨t%17,by omega⟩ b)

variable {x : Row} {b : Bool} {t : Nat}

theorem Left.next (h : Left x t) (e : x 1 = read (answer b) t) :
    Left (step x) (t+1) := by
  intro n
  rw [step,show -(n:Int)-1= -((n+1:Nat):Int) by omega,h,h,backward]
  have cancel (a b c : Bool) : localRule (localRule a b c) b c = a := by
    simp [localRule,Bool.xor_assoc]
  cases n with
  | zero =>
    rw [show -(↑(0:Nat):Int)+1=1 by decide,e]
    change localRule (localRule (col 0 (t+1)) (col 0 t) (read (answer false) t))
      (col 0 t) (read (answer b) t) = _
    rw [feedback b,cancel]
  | succ n =>
    rw [show -((n+1:Nat):Int)+1= -(n:Int) by omega,h]
    exact cancel _ _ _

private def scan (b : Bool) (goal : Nat) : Nat → Nat
  | 0 => goal
  | n+1 =>
    let t := 17-(n+1)
    mask 13 false (read (answer b) t) &&& pre 13 (read command t) (scan b goal n)

private def refines (b : Bool) : Nat → Nat
  | 0 => full 13
  | d+1 => scan b (refines b d) 17

private def zone (b : Bool) := refines b (if b then 3 else 5)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
private theorem check : ∀ b : Bool, scan b (zone b) 17 = zone b ∧
     (zone b).testBit (5078 + b.toNat)=true := by decide +kernel

def Ready (x : Row) (b : Bool) (t : Nat) :=
  Left x t ∧ Member x 0 13 (scan b (zone b) (17-t%17))

private theorem Ready.checked (h : Ready x b t) :
    x 1 = read (answer b) t ∧
    Member (step x) 0 13 (scan b (zone b) (17-t%17-1)) := by
  have eq : 17-t%17 = 17-t%17-1+1 := by omega
  have cur := h.2
  rw [eq,scan,show 17-(17-t%17-1+1)=t%17 by omega] at cur
  simp only [Member,Nat.testBit_and,Bool.and_eq_true,read,Nat.mod_mod] at cur
  obtain ⟨one,tail⟩ := cur
  constructor
  · rw [mask] at one
    have shortBit : (word x (0+1) 13).testBit 0 = x 1 := word_bit _ _ (by decide)
    change x 1 = (answer b).testBit (t%17)
    cases u : (answer b).testBit (t%17) <;>
      simp only [u,if_false,if_true,Bool.false_eq_true,full_bit,decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide) (short x _ 13),
        shortBit,Nat.testBit_xor] at one <;> simpa using one
  have a : x 0 = command.testBit (t%17) := h.1 0
  rw [←a] at tail
  exact pre_step _ _ _ _ tail

theorem Ready.next (h : Ready x b t) : Ready (step x) b (t+1) := by
  obtain ⟨one,tail⟩ := h.checked
  refine ⟨h.1.next one,?_⟩
  by_cases last : t%17=16
  · rw [last,show 17-16-1=0 by decide,scan] at tail
    rw [show 17-(t+1)%17=17 by omega,(check b).1]
    exact tail
  rw [show 17-(t+1)%17=17-t%17-1 by omega]
  exact tail


theorem Ready.sample (h : Ready x b t) : x 1 = read (answer b) t := h.checked.1

def alarm : Detector := ⟨-4,[false,false,true,false,true,true],by decide⟩

private theorem alarm_iff (x : Row) :
    alarm.fires x ↔ x (-4)=false ∧ x (-3)=false ∧ x (-2)=true ∧
      x (-1)=false ∧ x 0=true ∧ x 1=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,
      h ⟨4,by decide⟩,h ⟨5,by decide⟩⟩
  · rintro ⟨a,b,c,d,e,f⟩ ⟨v,hv⟩
    change v<6 at hv
    match v with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | 5 => exact f
    | _+6 => omega

private theorem alarm_phase : ∀ j : Fin 17, ∀ b : Bool,
    (col 4 j.val=false ∧ col 3 j.val=false ∧ col 2 j.val=true ∧
     col 1 j.val=false ∧ col 0 j.val=true ∧ read (answer b) j.val=true)
    ↔ j.val=2 ∧ b=true := by decide +kernel

theorem Ready.report (h : Ready x b t) :
    alarm.fires x ↔ t%17=2 ∧ b=true := by
  have m (j : Nat) : col j t = col j (t%17) := by simp only [col,read,Nat.mod_mod]
  have e (j : Nat) := (h.1 j).trans (m j)
  have k : x 1=read (answer b) (t%17) := by rw [h.sample];simp only [read,Nat.mod_mod]
  rw [alarm_iff]
  have e4 : x (-4)=col 4 (t%17) := e _
  have e3 : x (-3)=col 3 (t%17) := e _
  have e2 : x (-2)=col 2 (t%17) := e _
  have e1 : x (-1)=col 1 (t%17) := e _
  have e0 : x 0=col 0 (t%17) := e 0
  rw [e4,e3,e2,e1,e0,k]
  exact alarm_phase ⟨t%17,by omega⟩ b

theorem Ready.run (h : Ready x b 0) (t : Nat) : Ready (Rule30.run x t) b t := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

def payload (b : Bool) (i : Int) := (5078+b.toNat).testBit (i-1).toNat

theorem start (a : Left x 0)
    (e : ∀ i : Int, 1≤i → i≤13 → x i = payload b i) : Ready x b 0 := by
  refine ⟨a,?_⟩
  have m : word x (0+1) 13 = 5078+b.toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases lt : k<13
    · rw [word_bit _ _ lt,e _ (by omega) (by omega),payload]
      congr 1
      omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) h),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide) h)]
  rw [Member,m,show 17-0%17=17 by decide,(check b).1]
  exact (check b).2

private theorem wrap (n : Nat) (hn : 296 ≤ n) :
    state n=state (296+(n-296)%816) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<1112
    · rw [Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le hn]
    have v := periodic (n-816) (by omega)
    rw [Nat.sub_add_cancel (by omega : 816≤n)] at v
    rw [v,ih (n-816) (by omega) (by omega),
      show (n-816-296)%816=(n-296)%816 by omega]

def seed (b : Bool) : Row := fun i =>
  if i≤0 then col (-i).toNat 0 else payload b i

private def span := 816
private def size := 309

def encode : Encoding where
  left := ⟨List.ofFn (fun j : Fin span => col (296+j.val) 0),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := -295
  data w := List.ofFn (fun i : Fin size => seed (w.head?.getD false) (i.val-295))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem encoded (w : List Bool) (i : Int) (hi : i≤13) :
    encode.row w i = seed (w.head?.getD false) i := by
  simp only [Encoding.row,encode,List.length_ofFn]
  split
  · rename_i h
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,
      seed,if_pos (by omega : i≤0),col]
    rw [wrap (-i).toNat (by omega)]
    unfold span
    congr 4
    omega
  rw [dif_pos (by unfold size;omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  congr 1
  omega

theorem initialized (w : List Bool) :
    Ready (encode.row w) (w.head?.getD false) 0 := by
  apply start
  · intro n
    rw [encoded _ _ (by omega),seed,if_pos (by omega)]
    congr 1
    omega
  intro i lo hi
  rw [encoded _ _ hi,seed,if_neg (by omega)]

theorem detects (w : List Bool) (t : Nat) :
    alarm.fires (run (encode.row w) t) ↔ t%17=2 ∧ w.head?.getD false=true :=
  ((initialized w).run t).report


def target (b : Bool) := zone b

theorem enter (h : Left x 0) (m : Member x 0 13 (target b)) : Ready x b 0 := by
  refine ⟨h,?_⟩
  rw [show 17-0%17=17 by decide,(check b).1]
  exact m

end Rule30.Latched
