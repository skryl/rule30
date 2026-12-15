import Rule30.QuickStopStep
import Rule30.WatchedEncoding

/-! A candidate word for the third column has four undetermined
bits. Each entry lists a nine-bit spatial word and a bit set of the
remaining candidates. The update intersects that bit set with the
current observation before advancing the spatial word. -/
namespace Rule30.Quick.Stop.Filter

def sample (x : Row) (n : Nat) :=
  Watched.pack (List.ofFn (fun j : Fin n => x (3+↑j.val)))

theorem bit (x : Row) (n i : Nat) (h : i<n) :
    (sample x n).testBit i=x (3+↑i) := by
  simp [sample,Watched.pack_bit,List.getElem?_eq_getElem,h]

theorem short (x : Row) (n : Nat) : sample x n<2^n := by
  have e : sample x n=sample x n%2^n := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases b : i<n
    · simp [Nat.testBit_mod_two_pow,b]
    simp [sample,Watched.pack_bit,List.getElem?_eq_none,Nat.testBit_mod_two_pow,b]
  exact e.symm ▸ Nat.mod_lt (sample x n) (Nat.two_pow_pos n)

theorem tick (x : Row) :
    ∃ b : Bool, sample (step x) 9=Watched.tick (x 2) (entry 9 (sample x 9) b)%512 := by
  have h : sample x 10%2^9=sample x 9 := by
    rw [←Nat.mod_eq_of_lt (short x 9)]
    exact Twenty.equal_mod (fun i l => by rw [bit _ _ _ (by omega),bit _ _ _ l])
  obtain ⟨b,q⟩ := append (sample x 10) 9
  rw [Nat.mod_eq_of_lt (short x 10),h] at q
  refine ⟨b,?_⟩
  rw [←q,←Nat.mod_eq_of_lt (short (step x) 9)]
  apply Twenty.equal_mod
  intro i l
  rw [bit _ _ _ l,step]
  cases i with
  | zero => rw [Watched.tick_zero,bit _ _ _ (by decide),bit _ _ _ (by decide)];rfl
  | succ j =>
    rw [Watched.tick_next,bit _ _ _ (by omega),bit _ _ _ (by omega),bit _ _ _ (by omega),
      show (3:Int)+↑(j+1:Nat)-1=3+↑j by omega,
      show (3:Int)+↑(j+1:Nat)+1=3+↑(j+2:Nat) by omega]

def pattern (j : Nat) : Nat → Bool
  | 1 => j.testBit 0
  | 3 => j.testBit 1
  | 8 => j.testBit 2
  | 10 => j.testBit 3
  | i => (0x20:Nat).testBit i

def yes : Nat → Nat
  | 1 => 0xaaaa
  | 3 => 0xcccc
  | 5 => 0xffff
  | 8 => 0xf0f0
  | 10 => 0xff00
  | _ => 0

def allow (d : Nat) (v : Bool) := if v then yes d else 65535 ^^^ yes d

theorem observe : ∀ j : Fin 16, ∀ d : Fin 11,
    (allow d.val (pattern j.val d.val)).testBit j.val=true := by decide +kernel

structure Table where
  size : Nat
  entries : Nat
  edges : Nat

def Table.cell (a : Table) (i : Nat) := (a.entries >>> (25*i))%512

def Table.mask (a : Table) (i : Nat) := (a.entries >>> (25*i+9))%65536

def Table.route (a : Table) (i : Nat) (b : Bool) :=
  (a.edges >>> (9*(2*i+b.toNat)))%512

abbrev Table.valid (a next : Table) (d : Nat) :=
  ∀ i : Fin a.size,
    let z := a.cell i.val
    let s := a.mask i.val &&& allow d (z.testBit 0)
    s≠0 → ∀ b : Bool,
      let j := a.route i.val b
      j<next.size ∧ Watched.tick ((0x7af:Nat).testBit d) (entry 9 z b)%512=next.cell j ∧
        s &&& next.mask j=s

def Table.permits (a : Table) (x : Row) (j : Nat) :=
  ∃ i : Fin a.size, sample x 9=a.cell i.val ∧ (a.mask i.val).testBit j=true

theorem Table.advance {a next : Table} {x : Row} {d j : Nat}
    (h : a.valid next d) (p : a.permits x j) (l : j<16) (e : d<11)
    (u : x 2=(0x7af:Nat).testBit d) (v : x 3=pattern j d) :
    next.permits (step x) j := by
  obtain ⟨i,g,r⟩ := p
  let s := a.mask i.val &&& allow d ((a.cell i.val).testBit 0)
  have w : s.testBit j=true := by
    have y : (sample x 9).testBit 0=x 3 := bit x 9 0 (by decide)
    rw [g,v] at y
    unfold s
    rw [Nat.testBit_and,y,r]
    exact observe ⟨j,l⟩ ⟨d,e⟩
  have y : s≠0 := by intro a;simp [a] at w
  obtain ⟨b,f⟩ := tick x
  obtain ⟨bnd,m,q⟩ := h i y b
  refine ⟨⟨_,bnd⟩,?_,?_⟩
  · rw [f,u,g];exact m
  change s &&& next.mask _=s at q
  have z := congrArg (fun a : Nat => a.testBit j) q
  simp only [Nat.testBit_and,w,Bool.true_and] at z
  exact z

end Rule30.Quick.Stop.Filter
