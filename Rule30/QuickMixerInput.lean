import Rule30.QuickMixerPair

/-!
A fixed encoding for each finite cyclic program. Its two tails are
independent of all three input bits and the whole suffix.
-/
namespace Rule30.Quick.Seven.Mixer
open Jump (saved)

variable (r : Decade.Rail)

def Periodic (k d : Nat) := ∀ i, k≤i → prelude r (i+d)=prelude r i

variable {k d : Nat}

variable {r}

private theorem reduced (y : Periodic r k d) (a : 0<d) (i : Nat) :
    prelude r (i%d+k)=prelude r (i+k) := by
  by_cases h : i<d
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h),reduced y a (i-d),
    ←y (i-d+k) (by omega),show i-d+k+d=i+k by omega]
termination_by i

variable (r)

def size (k : Nat) (w : List Bool) := k+168+(w.drop 3).length
def origin (k : Nat) : Int := 1-↑k
def body (w : List Bool) :=
  seed r (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false) (saved (w.drop 3))
def encoding (k d : Nat) (a : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => prelude r (i.val+k)),by rw [List.length_ofFn];exact a⟩
  right := ⟨[false],by decide⟩
  start _ := origin k
  data w := List.ofFn (fun i : Fin (size k w) => body r w (origin k+↑i.val))

variable {r}

theorem layout (y : Periodic r k d) (a : 0<d) (w : List Bool) :
    (encoding r k d a).row w=body r w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin k
  · rw [if_pos (show i<(encoding r k d a).start w from lo)]
    let j := (origin k-i-1).toNat
    have h : (encoding r k d a).left.read ((encoding r k d a).start w-i-1).toNat=
        prelude r (j+k) := by
      simp only [encoding,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact reduced y a j
    rw [h,body,seed,setUp,show i= -↑(j+k) by unfold j;unfold origin at *;omega,Decade.west]
  rw [if_neg (show ¬i<(encoding r k d a).start w from lo)]
  have l : ((encoding r k d a).data w).length=size k w := List.length_ofFn
  have s : (encoding r k d a).start w=origin k := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin k+↑(i-origin k).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-168).toNat
    have t : (w.drop 3).length+1≤j := by unfold j;unfold size origin at h;omega
    rw [body,show i=168+↑j by unfold j;unfold size origin at h;omega,
      suffix,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro y;simp [Period.read]) _

theorem compiler {p : Tape} {n : Nat} (h : ∀ i, p (i+(n+1))=p i) :
    ∃ e : Encoding, ∀ (a b c : Bool) (w : List Bool),
      let z := e.row (a::b::c::w)
      z=seed (rail p n 0) a b c (saved w) ∧ Execution p z ∧ value z 0=a := by
  obtain ⟨k,d,q,_,y⟩ := periodic p n
  change Periodic (rail p n 0) k d at y
  refine ⟨encoding (rail p n 0) k d q,?_⟩
  intro a b c w
  dsimp only
  rw [layout y q]
  have s := (loaded a b c (saved w)).1
  exact ⟨rfl,execute (wired h) s,(start _ s).2.2.1⟩

theorem alarm : ∃ e : Encoding, ∀ (a b c : Bool) (w : List Bool),
    let z := e.row (a::b::c::w)
    z=seed (rail watch 1 0) a b c (saved w) ∧ Test z a b c ∧
    (∀ t, (mark false).fires (run z t) ↔ ∃ k, t=101+108*k ∧ Heard z k) := by
  obtain ⟨e,g⟩ := compiler (n:=1) period
  refine ⟨e,?_⟩
  intro a b c w
  obtain ⟨q,h,_⟩ := g a b c w
  refine ⟨q,?_,h.alarm⟩
  dsimp only
  rw [q]
  exact test (wired (n:=1) period) _ _ _ _

end Rule30.Quick.Seven.Mixer
