import Rule30.DoubleRelayBobbinTrackPick

/-! Interpolate several finite tracks into one ordinary bit string.
Requests may coincide. All-high padding can overlap even at different
strides. The actual writer only consults the first matching request. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Request where
  M : Nat
  z : Nat
  v : Word
deriving DecidableEq, Repr

def Request.Valid (N : Nat) (r : Request) : Prop :=
  0<r.M ∧ r.z<r.M ∧ r.M ∣ N ∧ r.v.length=N/r.M

structure Accepted (N : Nat) (rs : List Request) : Prop where
  valid : ∀r∈rs,r.Valid N
  agree : ∀r∈rs,∀s∈rs,∀i : Nat,i%r.M=r.z → i%s.M=s.z →
    r.v=s.v ∨ (r.v=List.replicate (N/r.M) true ∧ s.v=List.replicate (N/s.M) true)

def cell (rs : List Request) (i : Nat) : Bool :=
  match rs.find? (fun r => i%r.M == r.z) with
  | none => false
  | some r => r.v[i/r.M]?.getD false

def fill (N : Nat) (rs : List Request) : Word :=
  List.ofFn fun i : Fin N => cell rs i.val

theorem fill_length (N : Nat) (rs : List Request) : (fill N rs).length=N :=
  List.length_ofFn

variable {N i : Nat} {rs : List Request} {r s : Request}

theorem Request.Valid.bound (h : r.Valid N) (l : i<N) : i/r.M<r.v.length := by
  rw [h.2.2.2,Nat.div_lt_iff_lt_mul h.1,Nat.mul_comm,Nat.mul_div_cancel' h.2.2.1]
  exact l

theorem Request.Valid.stride (h : r.Valid N) (g : s.Valid N) (l : 0<N)
    (e : r.v=s.v) : r.M=s.M := by
  have u : r.M*r.v.length=N := by rw [h.2.2.2,Nat.mul_div_cancel' h.2.2.1]
  have v : s.M*r.v.length=N := by rw [e,g.2.2.2,Nat.mul_div_cancel' g.2.2.1]
  have t : 0<r.v.length := by
    apply Classical.byContradiction
    intro w
    rw [Nat.eq_zero_of_not_pos w,Nat.mul_zero] at u
    omega
  exact Nat.eq_of_mul_eq_mul_right t (u.trans v.symm)

theorem Accepted.coincide (h : Accepted N rs) (hr : r∈rs) (hs : s∈rs) (l : i<N)
    (a : i%r.M=r.z) (b : i%s.M=s.z) : r.v[i/r.M]?=s.v[i/s.M]? := by
  have u := h.valid r hr
  have v := h.valid s hs
  rcases h.agree r hr s hs i a b with e|⟨p,q⟩
  · rw [u.stride v (by omega) e,e]
  have j := u.bound l
  have k := v.bound l
  rw [u.2.2.2] at j
  rw [v.2.2.2] at k
  rw [p,q,List.getElem?_replicate,List.getElem?_replicate,if_pos j,if_pos k]

theorem fill_at (h : Accepted N rs) (hr : r∈rs) (l : i<N) (a : i%r.M=r.z) :
    (fill N rs)[i]?=r.v[i/r.M]? := by
  have p : (rs.find? (fun s => i%s.M == s.z)).isSome=true :=
    List.find?_isSome.mpr ⟨r,hr,beq_iff_eq.mpr a⟩
  obtain ⟨s,g⟩ := Option.isSome_iff_exists.mp p
  have c := List.find?_some g
  have b : i%s.M=s.z := beq_iff_eq.mp c
  have e := h.coincide (List.mem_of_find?_eq_some g) hr l b a
  rw [fill,List.getElem?_ofFn,dif_pos l]
  change some (cell rs i)=_
  rw [cell,g]
  change some (s.v[i/s.M]?.getD false)=_
  rw [e,List.getElem?_eq_getElem ((h.valid r hr).bound l)]
  rfl

theorem interpolate (h : Accepted N rs) {r : Request} (hr : r∈rs) :
    pick r.M r.z (fill N rs)=r.v := by
  have v := h.valid r hr
  have len := pick_length_of_dvd v.1 v.2.1 (fill N rs) (fill_length N rs) v.2.2.1
  apply List.ext_getElem?
  intro j
  by_cases l : j<(pick r.M r.z (fill N rs)).length
  · have e := (pick_index v.1 _ _ _).mp l
    rw [fill_length] at e
    have b : (r.M*j+r.z)%r.M=r.z := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt v.2.1]
    rw [pick_at v.1 v.2.1,fill_at h hr e b,Nat.mul_add_div v.1,Nat.div_eq_of_lt v.2.1,Nat.add_zero]
  rw [List.getElem?_eq_none (Nat.le_of_not_lt l),List.getElem?_eq_none (by
      rw [v.2.2.2,←len];omega)]

theorem interpolate_all (h : Accepted N rs) :
    ∃P : Word,P.length=N ∧ ∀r∈rs,pick r.M r.z P=r.v :=
  ⟨fill N rs,fill_length N rs,fun _ hr => interpolate h hr⟩

end Rule30.DoubleRelay.Bobbin.Track
