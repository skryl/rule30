import Rule30.HiddenTileSirenCheck

namespace Rule30.HiddenTile.Siren

variable {a b t s r u : Nat}

theorem cell_eq (e : t%14=s%14) (h : index r=index u) : cell t r=cell s u := by
  unfold cell word
  rw [e,h]

theorem same (e : t%14=s%14) : field t=field s :=
  funext fun _ => cell_eq e rfl

theorem modulo (t : Nat) : field t=field (t%14) := same (by omega)

theorem internal (t n : Nat) :
    cell (t+1) (n+1)=localRule (cell t (n+2)) (cell t (n+1)) (cell t n) := by
  let k := if n<9 then n else 9+(n-9)%728
  have w (u : Nat) : index (n+u)=index (k+u) := by
    unfold index k
    repeat' first | split | omega
  have z := checks ⟨t%14,by omega⟩ ⟨k,by unfold k;split <;> omega⟩
  rw [cell_eq (s:=t%14+1) (by omega) (w 1),cell_eq (s:=t%14) (by omega) (w 2),
    cell_eq (s:=t%14) (by omega) (w 1),
    cell_eq (t:=t) (r:=n) (s:=t%14) (u:=k) (by omega) (by simpa using w 0)]
  exact z

theorem moves (t : Nat) (i : Int) (hi : i<87) : field (t+1) i=step (field t) i := by
  let n := (86-i).toNat
  unfold step field
  rw [show (87-i).toNat=n+1 by unfold n;omega,
    show (87-(i-1)).toNat=n+2 by unfold n;omega,
    show (87-(i+1)).toNat=n by unfold n;omega,internal]

theorem last (t : Nat) : field t 87=decide (t%14<13) ∧
    field (t+1) 87=localRule (field t 86) (field t 87) false := by
  rw [modulo t,same (t:=t+1) (s:=t%14+1) (by omega)]
  exact boundary ⟨t%14,by omega⟩

theorem found (t r : Nat) (h : 9≤r) : ∃ s, r≤s ∧ s<r+60 ∧ anchor t s := by
  let k := (r-9+27)/28
  obtain ⟨d,dz⟩ := Classical.not_forall.mp (anchors ⟨t%14,by omega⟩ ⟨k%26,by omega⟩)
  have z := Classical.byContradiction dz
  let s := 9+28*k+d.val
  have e (u : Nat) : index (s+u)=index (9+28*(k%26)+d.val+u) := by
    unfold index s
    split <;> split <;> omega
  have a : anchor t s := by
    unfold anchor
    rw [cell_eq (s:=t%14) (by omega) (e 1),cell_eq (s:=t%14) (by omega) (e 2),
      cell_eq (s:=t%14) (u:=9+28*(k%26)+d.val) (by omega) (by simpa using e 0)]
    exact z
  exact ⟨s,by unfold s k;omega,by unfold s k;omega,a⟩

theorem witness (t : Nat) (b : Int) (h : b≤0) :
    ∃ j, b-62≤j ∧ j+2<b ∧ field t j=false ∧ field t (j+1)=true ∧ field t (j+2)=false := by
  obtain ⟨s,l,u,a,c,d⟩ := found t (88-b).toNat (by omega)
  refine ⟨85-↑s,by omega,by omega,?_⟩
  unfold field
  rw [show ((87:Int)-(85-↑s)).toNat=s+2 by omega,show ((87:Int)-(85-↑s+1)).toNat=s+1 by omega,
    show ((87:Int)-(85-↑s+2)).toNat=s by omega]
  exact ⟨d,c,a⟩

end Rule30.HiddenTile.Siren
