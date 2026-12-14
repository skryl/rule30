import Rule30.QuickJumpData

/-!
A finite word between common periodic tails. The first two input
letters are the raw operands, followed by an arbitrary Boolean
suffix. The suffix is terminated by a one so even its length can
be recovered later.
-/
namespace Rule30.Quick.Seven.Jump

def saved (w : List Bool) := Watched.pack (w++[true])
def size (n : Nat) (w : List Bool) := margin n+time n+26+(w.drop 2).length
def origin (n : Nat) : Int := 1-↑(margin n)
def body (n : Nat) (g : Fin 16) (w : List Bool) :=
  initial n g (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2))
def code (n : Nat) (g : Fin 16) : Encoding where
  left := ⟨List.ofFn fun i : Fin 155 => Decade.ground 0 i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := origin n
  data w := List.ofFn fun i : Fin (size n w) => body n g w (origin n+↑i.val)

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem encoding : (code n g).row w=body n g w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin n
  · rw [if_pos (show i<(code n g).start w from lo)]
    let j := (origin n-i-1).toNat
    have h : (code n g).left.read ((code n g).start w-i-1).toNat=Decade.ground 0 j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact ground_mod j
    rw [h,body,show i= -↑(j+margin n) by unfold j;unfold origin at *;omega,tail]
  rw [if_neg (show ¬i<(code n g).start w from lo)]
  have l : ((code n g).data w).length=size n w := List.length_ofFn
  have s : (code n g).start w=origin n := rfl
  dsimp only
  split
  · next h =>
      simp only [code,List.get_eq_getElem,List.getElem_ofFn]
      rw [show origin n+↑(i-origin n).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-↑(time n)-26).toNat
    have t : (w.drop 2).length+1≤j := by unfold j;unfold size origin at h;omega
    rw [body,show i=↑(time n)+26+↑j by unfold j;unfold size origin at h;omega,
      after,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded : (code n g).row (a::b::w)=initial n g a b (saved w) := by
  rw [encoding];rfl

theorem computes (t : Nat) (v : Bool) :
    (detector v).fires (run ((code n g).row (a::b::w)) t) ↔
      t=4259+70*n ∧ v=Program.value g a b := by
  rw [encoded,unique_report,show date n=4259+70*n by unfold date time;omega]

theorem detects :
    (detector true).eventually ((code n g).row (a::b::w)) ↔ Program.value g a b=true := by
  rw [encoded,eventually,eq_comm]

theorem branches :
    Branch (run ((code n g).row (a::b::w)) (date n)) (Program.value g a b) := by
  rw [encoded];exact feedback _ _ _ _ _

def store (k : Nat) := Decade.round (rest (task n g a b (saved w))) k

theorem store_row (k : Nat) :
    run ((code n g).row (a::b::w)) (time n+48+10*k)=Decade.row (store n g a b w k) := by
  rw [encoded,run_add,(running _ _ _ _ _).1,Decade.full (running _ _ _ _ _).2];rfl

theorem extent (k : Nat) :
    Watched.Top (store n g a b w k) (2*time n+73+w.length+10*k) := by
  have p := Watched.terminated w
  have y : Watched.Top (word n (select g) a b (saved w)) (time n+25+w.length) := by
    constructor
    · rw [word_bit,if_neg (by omega),Nat.add_sub_cancel_left]
      exact p.1
    intro i hi
    rw [word_bit,if_neg (by omega)]
    exact p.2 _ (by omega)
  rw [show 2*time n+73+w.length+10*k=time n+25+w.length+time n+12+36+10*k by omega]
  exact Decade.grows (Decade.length (Decade.length (Decade.length y _ _) _ _) _ _) _

private theorem distinct {v : List Bool} (z : saved w=saved v) : w=v := by
  have p : Watched.Top (saved w) w.length := Watched.terminated w
  have q : Watched.Top (saved w) v.length := by rw [z];exact Watched.terminated v
  have e : w.length=v.length := by
    have s : ¬w.length<v.length := fun t => Bool.noConfusion (q.1.symm.trans (p.2 _ t))
    have j : ¬v.length<w.length := fun t => Bool.noConfusion (p.1.symm.trans (q.2 _ t))
    omega
  apply List.ext_getElem e
  intro i lo hi
  have h : (saved w).testBit i=(saved v).testBit i := by rw [z]
  simp only [saved,Watched.pack_bit,List.getElem?_append_left lo,
    List.getElem?_append_left hi,List.getElem?_eq_getElem lo,List.getElem?_eq_getElem hi] at h
  exact h

/-- Even after an arbitrary number of subsequent NAND passes,
the physical right half still distinguishes every pair of inputs. -/
theorem recover {c d : Bool} {v : List Bool} {k : Nat}
    (e : ∀ j : Nat, run ((code n g).row (a::b::w)) (time n+48+10*k) (1+↑j) =
      run ((code n g).row (c::d::v)) (time n+48+10*k) (1+↑j)) :
    a=c ∧ b=d ∧ w=v := by
  have h : store n g a b w k=store n g c d v k := by
    apply Nat.eq_of_testBit_eq
    intro i
    have p := e i
    rw [store_row,store_row,Decade.row,Decade.row,Decade.east,Decade.east] at p
    exact p
  have p : word n (select g) a b (saved w)=word n (select g) c d (saved v) :=
    retained n (s:=positive g) (k:=k) h
  have same : initial n g a b (saved w)=initial n g c d (saved v) := by
    rw [initial,initial,p]
  have x := congrFun same ↑(first n)
  have y := congrFun same ↑(second n)
  rw [raw,raw n g c d,if_pos rfl,if_pos rfl] at x
  have l : (↑(second n):Int)≠↑(first n) := by unfold second first;omega
  rw [raw,raw n g c d,if_neg l,if_neg l,if_pos rfl,if_pos rfl] at y
  refine ⟨x,y,distinct w ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  have s := congrFun same (↑(time n)+26+↑j)
  rw [after,after] at s
  exact s

end Rule30.Quick.Seven.Jump
