import Rule30.DoubleRelayBobbinTrackCompiler

/-! Every nonpadding expansion starts with one short shadow
or guard followed by at least one high padding slot. Its first
padding position is independent of the symbol and lane. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def slot := 16*a.B+1

theorem firstWidth (l : Lane) (s : Sym α) : (a.left c l s).length=slot a := by
  rw [Alphabet.left,Alphabet.block_length,slot]
  have e : width c a.B (parts c l s).1=16*a.B := by
    cases s <;> simp only [parts]
    all_goals first | rfl | (split <;> rfl)
  rw [e,show ([true] : Word).length=1 from rfl,Nat.add_comm]

theorem room (l : Lane) : slot a<a.room c l := by
  have h := a.fit c ((a.mem_slots c l .junk).mpr rfl)
  rw [firstWidth,Alphabet.right,show (parts c l .junk).2=[.guard] from rfl,
    Alphabet.tape,List.flatMap_singleton,Alphabet.block_length,
    show ([true] : Word).length=1 from rfl] at h
  omega

theorem margin (l : Lane) {s : Sym α} (g : s≠.junk) :
    0<a.front l s+a.back c l s := by
  have u := l.positive a.base
  have b := l.bound a.base
  have v := l.inside (a.inside s)
  have e : l.stride a.B≤16*a.B := by cases l <;> simp only [Lane.stride] <;> omega
  have m := width_lo c a.B g
  by_cases t : a.place s≤l.offset a.B
  · have d : l.addr a.B (a.place s)=l.offset a.B-a.place s := by
      rw [Lane.addr,Nat.mod_eq_of_lt v,show l.offset a.B+l.stride a.B-a.place s=
        l.offset a.B-a.place s+l.stride a.B by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have y : 1≤a.back c l s := by
      rw [Alphabet.back,d,Nat.le_div_iff_mul_le u,Nat.one_mul]
      omega
    omega
  have y : 1≤a.front l s := by
    rw [Alphabet.front,Nat.le_div_iff_mul_le u,Nat.one_mul]
    omega
  omega

theorem extra (l : Lane) {s : Sym α} (g : s≠.junk) (d : ok c l s=true) :
    0<a.extra c l s := by
  have t := margin a c l g
  have h := a.fit c ((a.mem_slots c l s).mpr d)
  have e : a.extra c l s=a.room c l+a.front l s+a.back c l s-
      (a.left c l s).length-(a.right c l s).length := by
    cases s <;> first | contradiction | rfl
  omega

end Rule30.Coupler.Beacon
