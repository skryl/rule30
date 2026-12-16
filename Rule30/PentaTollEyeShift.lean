import Rule30.PentaTollEyeSeed

/-! After the initial word has entered, each later arrival
of the timed line has exactly its sending label. -/
namespace Rule30.Penta.Toll.Eye
open Pitch (slide strip)
open DoubleRelay.Bobbin
set_option Elab.async false
variable {Q : Type} (u : Station.Driver Q) {x : Row}

theorem copied (g : u.Routes x) (k : Nat) (l : 2*u.N≤u.c.size+k) :
    inlet u x (u.c.size+k)=outlet u x k := by
  have a : 0<u.c.size+k := by have := u.c.large;omega
  have b : u.label (u.c.size+k)=u.label k := by
    rw [Nat.add_comm]
    exact labelPeriod _ _
  rw [inlet,outlet,names,names,b,u.contactTime _ a,g _ a,u.past _ l,Nat.add_sub_cancel_left]
  simp

theorem shifted (g : u.Routes x) (k n : Nat) (l : 2*u.N≤u.c.size+k) :
    slide (inlet u x) (u.c.size+k) n=slide (outlet u x) k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [slide,slide,copied u g k l,Nat.add_assoc,ih (k+1) (by omega)]

theorem timely (e : u.fits x) (g : u.Routes x) : Ordered u x := by
  intro k
  let d := 2*u.N-u.c.size
  have a : d≤2*u.N := by unfold d;omega
  have b : u.c.size+d=2*u.N := by have := header u;unfold d;omega
  rcases Nat.le_total k d with l|l
  · exact ⟨2*u.N,by rw [Matched,lampBlank u e g k (by omega),List.append_nil,startQueue u e g]⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨2*u.N+n,?_⟩
  have c : received u x (2*u.N) n=sentOut u x d n := by
    change strip (slide (inlet u x) _ _)=strip (slide (outlet u x) _ _)
    rw [←b,shifted u g _ _ (by omega)]
  rw [Matched,received,sentOut,merge,merge,Nat.zero_add,Nat.zero_add,←received,←sentOut,
    startQueue u e g,c,lampBlank u e g _ a,List.nil_append]

theorem Return.fifo {p : Two.CM.Table} {σ : Two.CM.State}
    (r : Return p σ x) (e : accepts x) : FIFO p σ x :=
  (order_iff p σ x).mp (timely _ (initial p σ x e) (route p σ x r))

end Rule30.Penta.Toll.Eye
