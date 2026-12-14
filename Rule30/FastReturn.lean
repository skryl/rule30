import Rule30.ReturnEncoding

/-!
A return mode at speed −3/5, preserving the bit at each boundary.
This mode uses an eventually periodic controller of spatial period 14.
-/
namespace Rule30.FastReturn
open Motion ReturnMemory Center Center.Cycle Center.Masks

def glide := words 10 817 142

def shoulder : List Bool := [true,true,true,true,false,false]

def rail (y : Tape) : Nat → Tape
  | 0 => y
  | m+1 => place (code (rail y m) glide) shoulder

def alarm : Detector :=
  ⟨-14,List.ofFn (fun i : Fin 16 => if i.val=15 then true else Latched.col (14-i.val) 0),
    by simp⟩

variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k m a d : Nat}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem check : ∀ b : Bool,
    incoming b &&& pins (scan 13 (incoming b) glide) shoulder=incoming b := by decide +kernel

private theorem start (h : In x j b) (p : Left x j (rail y (m+1))) :
    Left x (j-6) (code (rail y m) glide) ∧
    Member x (j-6) 13 (scan 13 (incoming b) glide) := by
  rw [rail] at p
  exact p.attach (restrict h (check b))

theorem next (h : In x j b) (p : Left x j (rail y (m+1))) :
    Left (run x 10) (j-6) (rail y m) ∧ In (run x 10) (j-6) b := by
  obtain ⟨u,v⟩ := start h p
  exact u.execute (by decide : 0<13) v

private theorem during {n w : Nat} {qs : Script}
    (h : Left x j (code y qs)) (pos : 0<n) (m : Member x j n (scan n w qs))
    (hd : d≤qs.length) : Left (run x d) j (code y (qs.drop d)) := by
  induction d generalizing x qs with
  | zero => simpa [run] using h
  | succ d ih =>
    cases qs with
    | nil => simp at hd
    | cons q qs =>
      rw [scan,Member,Nat.testBit_and,Bool.and_eq_true] at m
      have e : x j=q.1 := h.head
      rw [←e] at m
      have p := h.next (fun lo => mask_ok pos lo m.1)
      rw [List.drop_succ_cons,Nat.add_comm,run_add]
      exact ih p (pre_step _ _ _ _ m.2) (by simpa using hd)

theorem trace (h : In x j b) (p : Left x j (rail y (m+1))) (hd : d<10) :
    Left (run x d) (j-6) (code (rail y m) (glide.drop d)) := by
  obtain ⟨u,v⟩ := start h p
  exact during u (by decide : 0<13) v (Nat.le_of_lt hd)

theorem advance (h : In x j b) (p : Left x j (rail y m)) :
    Left (run x (10*m)) (j-6*(m:Int)) y ∧ In (run x (10*m)) (j-6*(m:Int)) b := by
  induction m generalizing x j with
  | zero => simpa [rail,run] using And.intro p h
  | succ m ih =>
    obtain ⟨q,r⟩ := next h p
    rw [show 10*(m+1)=10+10*m by omega,run_add,
      show j-6*↑(m+1:Nat)=j-6-6*(m:Int) by omega]
    exact ih r q

theorem rail_add (y : Tape) (m i : Nat) : rail y (m+i)=rail (rail y m) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,rail,ih,rail]

theorem sample (h : In x j b) (p : Left x j (rail y m)) (i : Nat) (hi : i≤m) :
    run x (10*i) (j-6*(i:Int)+1)=b := by
  rw [←Nat.sub_add_cancel hi,rail_add] at p
  exact (advance h p).2.value

def Mark (x : Row) := ∀ i : Fin 15, x (-↑i.val)=Latched.col i.val 0

theorem alarm_iff : alarm.fires x ↔ Mark x ∧ x 1=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨15,by simp [alarm]⟩⟩
    intro i
    have k := h ⟨14-i.val,by simp [alarm];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega : 14-i.val≠15),
      show 14-(14-i.val)=i.val by omega,show (-14:Int)+↑(14-i.val:Nat)= -↑i.val by omega] at k
    exact k
  rintro ⟨h,e⟩ ⟨i,hi⟩
  simp only [alarm,List.length_ofFn] at hi
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i at15
    rw [at15]
    exact e
  rw [show (-14:Int)+↑i= -↑(14-i:Nat) by omega]
  exact h ⟨14-i,by omega⟩

private theorem phase_marker : ∀ t : Fin 17,
    (∀ i : Fin 15, Latched.col i.val t.val=Latched.col i.val 0) ↔ t.val=0 := by
  decide +kernel

theorem restored (h : Latched.Ready x b d) :
    alarm.fires x ↔ d%17=0 ∧ b=true := by
  have q (n : Nat) : x (-↑n)=Latched.col n (d%17) := by
    rw [h.1];simp only [Latched.col,Latched.read,Nat.mod_mod]
  have u : Mark x ↔ d%17=0 := by
    simp only [Mark,q]
    exact phase_marker ⟨d%17,by omega⟩
  rw [alarm_iff,u]
  by_cases e : d%17=0
  · have v : x 1=b := by rw [h.sample,Latched.read,e];cases b <;>rfl
    rw [v]
  simp [e]

end Rule30.FastReturn
